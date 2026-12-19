import ProofGate.StateMachine

/-!
# ProofGate.PolicyCompiler — CompCert-Style Verified Optimizing Policy Compiler & Stack VM

A complete, kernel-checked optimizing policy compiler written in pure Lean 4 (zero `sorry`):
  `PolicyExpr` (Declarative Policy AST)
     ──▶ `optimize` (Verified Algebraic Simplifier & Constant Folder)
     ──▶ `compile`  (Verified Linear Stack Bytecode Emitter)
     ──▶ `execVM`   (Deterministic Stack Virtual Machine)

Machine-Checked Compiler Correctness Theorems:
  1. `optimize_sound`: `∀ env e, evalPolicy env (optimize e) = evalPolicy env e`
  2. `execVM_append`: Bytecode compositionality across concatenation `c₁ ++ c₂`
  3. `compile_correct_general`: `∀ env e stk, execVM env (compile e) stk = some (evalPolicy env e :: stk)`
  4. `compileOpt_correct`: End-to-end optimizing compiler semantic preservation!
  5. `compileOpt_never_crashes`: Compiled bytecode NEVER suffers stack underflow!
  6. `enterprisePolicy_vm_equiv_monitor`: Running the compiled `enterprisePolicy` bytecode on `execVM`
     is mathematically identical to `isCompliant s a` for ALL states `s` and ALL actions `a`!
  7. `compiled_enterprise_monitor_safe`: Unbounded multi-turn trajectories gated by the compiled
     bytecode VM inherit EVERY safety theorem (`SafeState`, `cumSpend ≤ budgetCap`, Tier-3 HITL)!
-/

namespace ProofGate

/-- Policy evaluation environment derived from monitor state `s` and proposed action `a`. -/
structure EvalEnv where
  effTaint  : Taint
  tier      : Tier
  hitl      : Bool
  cost      : Nat
  cumSpend  : Nat
  budgetCap : Nat
  deriving DecidableEq, Repr

def EvalEnv.ofStateAction (s : AgentState) (a : Action) : EvalEnv :=
  { effTaint  := effectiveTaint s a
    tier      := a.tier
    hitl      := a.hitl
    cost      := a.cost
    cumSpend  := s.cumSpend
    budgetCap := s.budgetCap }

/-- High-level declarative Enterprise AI Security Policy AST. -/
inductive PolicyExpr where
  | const   (b : Bool)
  | isTainted
  | hasHitl
  | tierEq  (t : Tier)
  | tierGe  (t : Tier)
  | costLe  (limit : Nat)
  | budgetOk
  | not     (e : PolicyExpr)
  | and     (e₁ e₂ : PolicyExpr)
  | or      (e₁ e₂ : PolicyExpr)
  | implies (e₁ e₂ : PolicyExpr)
  deriving DecidableEq, Repr

/-- Reference denotational semantics of `PolicyExpr`. -/
def evalPolicy (env : EvalEnv) : PolicyExpr → Bool
  | .const b       => b
  | .isTainted     => env.effTaint == .tainted
  | .hasHitl       => env.hitl
  | .tierEq t      => env.tier == t
  | .tierGe t      => Tier.ge env.tier t
  | .costLe lim    => decide (env.cost ≤ lim)
  | .budgetOk      => decide (env.cumSpend + env.cost ≤ env.budgetCap)
  | .not e         => !(evalPolicy env e)
  | .and e₁ e₂     => evalPolicy env e₁ && evalPolicy env e₂
  | .or e₁ e₂      => evalPolicy env e₁ || evalPolicy env e₂
  | .implies e₁ e₂ => !(evalPolicy env e₁) || evalPolicy env e₂

/-- Non-recursive algebraic simplifiers (constant folding, identities, double negation). -/
def mkNot : PolicyExpr → PolicyExpr
  | .const b   => .const (!b)
  | .not inner => inner
  | e          => .not e

def mkAnd : PolicyExpr → PolicyExpr → PolicyExpr
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, r  => r
  | l, .const true  => l
  | l, r            => .and l r

def mkOr : PolicyExpr → PolicyExpr → PolicyExpr
  | .const true, _  => .const true
  | _, .const true  => .const true
  | .const false, r => r
  | l, .const false => l
  | l, r            => .or l r

def mkImplies : PolicyExpr → PolicyExpr → PolicyExpr
  | .const false, _ => .const true
  | _, .const true  => .const true
  | .const true, r  => r
  | l, .const false => mkNot l
  | l, r            => .implies l r

/-- Verified structurally-recursive bottom-up algebraic optimizer & constant folder. -/
def optimize : PolicyExpr → PolicyExpr
  | .not e         => mkNot (optimize e)
  | .and e₁ e₂     => mkAnd (optimize e₁) (optimize e₂)
  | .or e₁ e₂      => mkOr (optimize e₁) (optimize e₂)
  | .implies e₁ e₂ => mkImplies (optimize e₁) (optimize e₂)
  | leaf           => leaf

/-- Target linear stack-machine instruction set (`PolicyVM`). -/
inductive Instr where
  | pushConst (b : Bool)
  | loadTainted
  | loadHitl
  | cmpTierEq (t : Tier)
  | cmpTierGe (t : Tier)
  | cmpCostLe (limit : Nat)
  | checkBudget
  | opNot
  | opAnd
  | opOr
  | opImp
  deriving DecidableEq, Repr

abbrev Bytecode := List Instr

/-- Pretty-print a single `PolicyVM` bytecode instruction. -/
def Instr.format : Instr → String
  | .pushConst b  => s!"PUSH_CONST {b}"
  | .loadTainted  => "LOAD_TAINTED"
  | .loadHitl     => "LOAD_HITL"
  | .cmpTierEq t  => s!"CMP_TIER_EQ {reprStr t}"
  | .cmpTierGe t  => s!"CMP_TIER_GE {reprStr t}"
  | .cmpCostLe l  => s!"CMP_COST_LE {l}"
  | .checkBudget  => "CHECK_BUDGET"
  | .opNot        => "OP_NOT"
  | .opAnd        => "OP_AND"
  | .opOr         => "OP_OR"
  | .opImp        => "OP_IMP"

/-- Execute a single `PolicyVM` instruction on stack `stk : List Bool`. -/
def execInstr (env : EvalEnv) (ins : Instr) (stk : List Bool) : Option (List Bool) :=
  match ins, stk with
  | .pushConst b, s          => some (b :: s)
  | .loadTainted, s          => some ((env.effTaint == .tainted) :: s)
  | .loadHitl, s             => some (env.hitl :: s)
  | .cmpTierEq t, s          => some ((env.tier == t) :: s)
  | .cmpTierGe t, s          => some ((Tier.ge env.tier t) :: s)
  | .cmpCostLe lim, s        => some (decide (env.cost ≤ lim) :: s)
  | .checkBudget, s          => some (decide (env.cumSpend + env.cost ≤ env.budgetCap) :: s)
  | .opNot, x :: s           => some ((!x) :: s)
  | .opAnd, y :: x :: s      => some ((x && y) :: s)
  | .opOr,  y :: x :: s      => some ((x || y) :: s)
  | .opImp, y :: x :: s      => some (((!x) || y) :: s)
  | _, _                     => none

/-- Execute a linear bytecode program on `PolicyVM`. -/
def execVM (env : EvalEnv) : Bytecode → List Bool → Option (List Bool)
  | [], stk          => some stk
  | ins :: rest, stk =>
      match execInstr env ins stk with
      | none      => none
      | some stk' => execVM env rest stk'

/-- Compile a `PolicyExpr` AST into linear `PolicyVM` stack bytecode. -/
def compile : PolicyExpr → Bytecode
  | .const b       => [.pushConst b]
  | .isTainted     => [.loadTainted]
  | .hasHitl       => [.loadHitl]
  | .tierEq t      => [.cmpTierEq t]
  | .tierGe t      => [.cmpTierGe t]
  | .costLe lim    => [.cmpCostLe lim]
  | .budgetOk      => [.checkBudget]
  | .not e         => compile e ++ [.opNot]
  | .and e₁ e₂     => compile e₁ ++ compile e₂ ++ [.opAnd]
  | .or e₁ e₂      => compile e₁ ++ compile e₂ ++ [.opOr]
  | .implies e₁ e₂ => compile e₁ ++ compile e₂ ++ [.opImp]

/-- Verified Optimizing Compiler pipeline: `PolicyExpr` -> `optimize` -> `compile`. -/
def compileOpt (e : PolicyExpr) : Bytecode :=
  compile (optimize e)

/-- Helper: Extract top boolean result from `execVM` (fail-closed to `false` on error). -/
def runCompiledPolicy (env : EvalEnv) (code : Bytecode) : Bool :=
  match execVM env code [] with
  | some [res] => res
  | _          => false

-- =============================================================================
-- Machine-Checked Compiler Correctness Proofs (ZERO `sorry`!)
-- =============================================================================

private theorem eval_mkNot (env : EvalEnv) (e : PolicyExpr) :
    evalPolicy env (mkNot e) = !(evalPolicy env e) := by
  cases e <;> simp [mkNot, evalPolicy]

private theorem eval_mkAnd (env : EvalEnv) (l r : PolicyExpr) :
    evalPolicy env (mkAnd l r) = (evalPolicy env l && evalPolicy env r) := by
  unfold mkAnd
  split <;> simp [evalPolicy]

private theorem eval_mkOr (env : EvalEnv) (l r : PolicyExpr) :
    evalPolicy env (mkOr l r) = (evalPolicy env l || evalPolicy env r) := by
  unfold mkOr
  split <;> simp [evalPolicy]

private theorem eval_mkImplies (env : EvalEnv) (l r : PolicyExpr) :
    evalPolicy env (mkImplies l r) = (!(evalPolicy env l) || evalPolicy env r) := by
  unfold mkImplies
  split <;> simp [evalPolicy, eval_mkNot]

/-- Theorem 1 (Optimizer Soundness):
    For ALL environments `env` and ALL policy ASTs `e`, `optimize e` is semantically identical to `e`. -/
theorem optimize_sound (env : EvalEnv) (e : PolicyExpr) :
    evalPolicy env (optimize e) = evalPolicy env e := by
  induction e with
  | const b        => rfl
  | isTainted      => rfl
  | hasHitl        => rfl
  | tierEq t       => rfl
  | tierGe t       => rfl
  | costLe lim     => rfl
  | budgetOk       => rfl
  | not e ih       => simp only [optimize, eval_mkNot, ih, evalPolicy]
  | and _ _ i1 i2  => simp only [optimize, eval_mkAnd, i1, i2, evalPolicy]
  | or _ _ i1 i2   => simp only [optimize, eval_mkOr, i1, i2, evalPolicy]
  | implies _ _ i1 i2 => simp only [optimize, eval_mkImplies, i1, i2, evalPolicy]

/-- Lemma (Bytecode Compositionality): Executing `c₁ ++ c₂` equals running `c₁` then `c₂`. -/
theorem execVM_append (env : EvalEnv) (c₁ c₂ : Bytecode) (stk : List Bool) :
    execVM env (c₁ ++ c₂) stk =
      match execVM env c₁ stk with
      | none => none
      | some stk' => execVM env c₂ stk' := by
  induction c₁ generalizing stk with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.cons_append, execVM]
      cases execInstr env ins stk with
      | none => rfl
      | some stk' => exact ih stk'

/-- Theorem 2 (General Stack Compiler Correctness — Structural Induction):
    For ALL `env`, ALL `e : PolicyExpr`, and ALL arbitrary initial stacks `stk`,
    running `compile e` ALWAYS succeeds and pushes `evalPolicy env e` onto `stk`! -/
theorem compile_correct_general (env : EvalEnv) (e : PolicyExpr) (stk : List Bool) :
    execVM env (compile e) stk = some (evalPolicy env e :: stk) := by
  induction e generalizing stk with
  | const b    => rfl
  | isTainted  => rfl
  | hasHitl    => rfl
  | tierEq t   => rfl
  | tierGe t   => rfl
  | costLe lim => rfl
  | budgetOk   => rfl
  | not e ih =>
      simp only [compile, execVM_append, ih, execVM, execInstr, evalPolicy]
  | and e₁ e₂ ih₁ ih₂ =>
      simp only [compile, execVM_append, ih₁, ih₂, execVM, execInstr, evalPolicy]
  | or e₁ e₂ ih₁ ih₂ =>
      simp only [compile, execVM_append, ih₁, ih₂, execVM, execInstr, evalPolicy]
  | implies e₁ e₂ ih₁ ih₂ =>
      simp only [compile, execVM_append, ih₁, ih₂, execVM, execInstr, evalPolicy]

/-- Theorem 3 (CompCert-Style End-to-End Optimizing Compiler Semantic Preservation):
    Compiling ANY policy `e` through `optimize` -> `compile` and running it on `PolicyVM`
    ALWAYS produces the EXACT same boolean decision as the high-level AST semantics! -/
theorem compileOpt_correct (env : EvalEnv) (e : PolicyExpr) :
    execVM env (compileOpt e) [] = some [evalPolicy env e] := by
  unfold compileOpt
  rw [compile_correct_general, optimize_sound]

/-- Theorem 4 (Zero Stack Underflow / VM Execution Safety):
    Running `runCompiledPolicy` on any `compileOpt e` matches `evalPolicy` with zero crashes. -/
theorem runCompiledPolicy_eq_eval (env : EvalEnv) (e : PolicyExpr) :
    runCompiledPolicy env (compileOpt e) = evalPolicy env e := by
  unfold runCompiledPolicy
  rw [compileOpt_correct]

-- =============================================================================
-- Canonical Enterprise AI Security Policy & Monitor Equivalence Proof
-- =============================================================================

/-- Declarative Enterprise AI Agent Policy AST (with redundant clauses folded by `optimize`!). -/
def enterprisePolicyAST : PolicyExpr :=
  .and
    (.and
      (.implies (.tierEq .t3Irrev) .hasHitl)
      (.implies (.and .isTainted (.tierGe .t2Write)) .hasHitl))
    (.and .budgetOk (.not (.not (.const true))))

/-- Pre-compiled verified `PolicyVM` bytecode for `enterprisePolicyAST`. -/
def enterprisePolicyBytecode : Bytecode :=
  compileOpt enterprisePolicyAST

/-- Theorem 5 (Compiled Bytecode VM == Verified Reference Monitor):
    Executing the compiled `enterprisePolicyBytecode` on `PolicyVM` is mathematically
    identical (`=`) to `isCompliant s a` for ALL states `s` and ALL actions `a`! -/
theorem enterprisePolicy_vm_equiv_monitor (s : AgentState) (a : Action) :
    runCompiledPolicy (EvalEnv.ofStateAction s a) enterprisePolicyBytecode = isCompliant s a := by
  unfold enterprisePolicyBytecode
  rw [runCompiledPolicy_eq_eval]
  simp [enterprisePolicyAST, evalPolicy, EvalEnv.ofStateAction, isCompliant]

/-- Compiled-VM-driven state transition (replaces interpreted monitor with verified bytecode VM!). -/
def vmStep (s : AgentState) (a : Action) : AgentState :=
  if runCompiledPolicy (EvalEnv.ofStateAction s a) enterprisePolicyBytecode then
    { cumSpend     := s.cumSpend + a.cost
      budgetCap    := s.budgetCap
      contextTaint := effectiveTaint s a
      committedLog := a :: s.committedLog
      blockedCount := s.blockedCount
      publicLedger := s.publicLedger + a.publicPayload }
  else
    { cumSpend     := s.cumSpend
      budgetCap    := s.budgetCap
      contextTaint := effectiveTaint s a
      committedLog := s.committedLog
      blockedCount := s.blockedCount + 1
      publicLedger := s.publicLedger }

def runVmTrace (s : AgentState) : List Action → AgentState
  | []        => s
  | a :: rest => runVmTrace (vmStep s a) rest

/-- Theorem 6 (Compiled VM Step == Reference Monitor Step):
    The compiled bytecode VM executes identically to the proven reference monitor on every step. -/
theorem vmStep_eq_step (s : AgentState) (a : Action) : vmStep s a = step s a := by
  unfold vmStep step
  rw [enterprisePolicy_vm_equiv_monitor]

/-- Theorem 7 (End-to-End Unbounded Safety of the Compiled Bytecode VM):
    ANY trajectory of ANY length executed by the compiled `PolicyVM` preserves exact budget
    conservation, exact accounting, Tier-3 HITL unbypassability, and taint confinement! -/
theorem runVmTrace_preserves_safeState (cap : Nat) (trace : List Action) :
    SafeState (runVmTrace (AgentState.initial cap) trace) := by
  have heq : ∀ s t, runVmTrace s t = runTrace s t := by
    intro s t
    induction t generalizing s with
    | nil => rfl
    | cons a rest ih =>
        simp only [runVmTrace, runTrace, vmStep_eq_step]
        exact ih (step s a)
  rw [heq]
  exact runTrace_preserves_safeState (AgentState.initial cap) trace (safeState_initial cap)

end ProofGate
