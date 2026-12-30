import ProofGate.StateMachine
import ProofGate.Airlock

/-!
# ProofGate.PolicyCompiler — CompCert-Style Verified Optimizing Policy Compiler & Stack VM

A complete, kernel-checked optimizing policy compiler written in pure Lean 4 (zero `sorry`):
  `PolicyExpr` (Declarative Policy AST)
     ──▶ `optimize`       (Verified Algebraic Simplifier: const-fold, double-neg, idempotence, complements)
     ──▶ `compile`        (Verified Linear $O(n)$ Stack Bytecode Emitter via `compileAcc`)
     ──▶ `verifyBytecode` (Verified Static Stack-Discipline Bytecode Verifier)
     ──▶ `execVM`         (Deterministic Stack Virtual Machine)

Machine-Checked Compiler Correctness Theorems:
  1. `optimize_sound`: `∀ env e, evalPolicy env (optimize e) = evalPolicy env e`
  2. `execVM_append`: Bytecode compositionality across concatenation `c₁ ++ c₂`
  3. `compile_correct_general`: `∀ env e stk, execVM env (compile e) stk = some (evalPolicy env e :: stk)`
  4. `compileAcc_eq_append` / `compileLinear_eq_compile`: Linear $O(n)$ codegen proven equal to `compile`
  5. `compileOpt_correct`: End-to-end optimizing compiler semantic preservation!
  6. `verifyBytecode_sound` & `compileOpt_verifyBytecode`: Static stack-discipline safety for ANY bytecode!
  7. `enterprisePolicy_vm_equiv_monitor`: Running the compiled `enterprisePolicy` bytecode on `execVM`
     is mathematically identical to `isCompliant s a` for ALL states `s` and ALL actions `a`!
  8. `runVmTrace_preserves_safeState` & `runTwoRoomVmTrace_preserves_safeState`: Unbounded multi-turn
     trajectories (including Room-1 Airlock) gated by the compiled bytecode VM inherit EVERY safety theorem!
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

/-- Zero-axiom constructive extractor for `.const` literals. -/
@[inline] def PolicyExpr.asConst? : PolicyExpr → Option Bool
  | .const b     => some b
  | .isTainted   => none
  | .hasHitl     => none
  | .tierEq _    => none
  | .tierGe _    => none
  | .costLe _    => none
  | .budgetOk    => none
  | .not _       => none
  | .and _ _     => none
  | .or _ _      => none
  | .implies _ _ => none

/-- Zero-axiom constructive extractor for `.not` nodes. -/
@[inline] def PolicyExpr.asNot? : PolicyExpr → Option PolicyExpr
  | .const _     => none
  | .isTainted   => none
  | .hasHitl     => none
  | .tierEq _    => none
  | .tierGe _    => none
  | .costLe _    => none
  | .budgetOk    => none
  | .not inner   => some inner
  | .and _ _     => none
  | .or _ _      => none
  | .implies _ _ => none

/-- Non-recursive algebraic simplifiers (constant folding, identities, double negation,
    idempotence, contradiction/tautology complements, and reflexive/complement implication). -/
def mkNot (e : PolicyExpr) : PolicyExpr :=
  match e.asConst? with
  | some b => .const (!b)
  | none =>
      match e.asNot? with
      | some inner => inner
      | none       => .not e

def mkAnd (l r : PolicyExpr) : PolicyExpr :=
  match l.asConst? with
  | some false => .const false
  | some true  => r
  | none =>
      match r.asConst? with
      | some false => .const false
      | some true  => l
      | none =>
          if l = r then l
          else
            match l.asNot? with
            | some a => if a = r then .const false else .and l r
            | none =>
                match r.asNot? with
                | some b => if l = b then .const false else .and l r
                | none   => .and l r

def mkOr (l r : PolicyExpr) : PolicyExpr :=
  match l.asConst? with
  | some true  => .const true
  | some false => r
  | none =>
      match r.asConst? with
      | some true  => .const true
      | some false => l
      | none =>
          if l = r then l
          else
            match l.asNot? with
            | some a => if a = r then .const true else .or l r
            | none =>
                match r.asNot? with
                | some b => if l = b then .const true else .or l r
                | none   => .or l r

def mkImplies (l r : PolicyExpr) : PolicyExpr :=
  match l.asConst? with
  | some false => .const true
  | some true  => r
  | none =>
      match r.asConst? with
      | some true  => .const true
      | some false => mkNot l
      | none =>
          if l = r then .const true
          else
            match l.asNot? with
            | some a => if a = r then r else .implies l r
            | none =>
                match r.asNot? with
                | some b => if l = b then mkNot l else .implies l r
                | none   => .implies l r

/-- Verified structurally-recursive bottom-up algebraic optimizer & constant folder. -/
def optimize : PolicyExpr → PolicyExpr
  | .const b       => .const b
  | .isTainted     => .isTainted
  | .hasHitl       => .hasHitl
  | .tierEq t      => .tierEq t
  | .tierGe .t0Read => .const true
  | .tierGe .t1Draft => .tierGe .t1Draft
  | .tierGe .t2Write => .tierGe .t2Write
  | .tierGe .t3Irrev => .tierGe .t3Irrev
  | .costLe lim    => .costLe lim
  | .budgetOk      => .budgetOk
  | .not e         => mkNot (optimize e)
  | .and e₁ e₂     => mkAnd (optimize e₁) (optimize e₂)
  | .or e₁ e₂      => mkOr (optimize e₁) (optimize e₂)
  | .implies e₁ e₂ => mkImplies (optimize e₁) (optimize e₂)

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

/-- Execute a single `PolicyVM` instruction on stack `stk : List Bool`.
    Dispatches on `ins` with explicit 1-level matches for zero-axiom constructive reduction and jump-table codegen. -/
@[inline] def execInstr (env : EvalEnv) (ins : Instr) (stk : List Bool) : Option (List Bool) :=
  match ins with
  | .pushConst b  => some (b :: stk)
  | .loadTainted  => some ((env.effTaint == .tainted) :: stk)
  | .loadHitl     => some (env.hitl :: stk)
  | .cmpTierEq t  => some ((env.tier == t) :: stk)
  | .cmpTierGe t  => some ((Tier.ge env.tier t) :: stk)
  | .cmpCostLe l  => some (decide (env.cost ≤ l) :: stk)
  | .checkBudget  => some (decide (env.cumSpend + env.cost ≤ env.budgetCap) :: stk)
  | .opNot =>
      match stk with
      | []     => none
      | x :: s => some ((!x) :: s)
  | .opAnd =>
      match stk with
      | [] => none
      | y :: s1 =>
          match s1 with
          | []     => none
          | x :: s => some ((x && y) :: s)
  | .opOr =>
      match stk with
      | [] => none
      | y :: s1 =>
          match s1 with
          | []     => none
          | x :: s => some ((x || y) :: s)
  | .opImp =>
      match stk with
      | [] => none
      | y :: s1 =>
          match s1 with
          | []     => none
          | x :: s => some (((!x) || y) :: s)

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

/-- Linear-time $O(n)$ difference-list bytecode emitter avoiding quadratic list appends. -/
def compileAcc : PolicyExpr → Bytecode → Bytecode
  | .const b,       acc => .pushConst b :: acc
  | .isTainted,     acc => .loadTainted :: acc
  | .hasHitl,       acc => .loadHitl :: acc
  | .tierEq t,      acc => .cmpTierEq t :: acc
  | .tierGe t,      acc => .cmpTierGe t :: acc
  | .costLe lim,    acc => .cmpCostLe lim :: acc
  | .budgetOk,      acc => .checkBudget :: acc
  | .not e,         acc => compileAcc e (.opNot :: acc)
  | .and e₁ e₂,     acc => compileAcc e₁ (compileAcc e₂ (.opAnd :: acc))
  | .or e₁ e₂,      acc => compileAcc e₁ (compileAcc e₂ (.opOr :: acc))
  | .implies e₁ e₂, acc => compileAcc e₁ (compileAcc e₂ (.opImp :: acc))

/-- Linear-time $O(n)$ entrypoint equivalent to `compile`. -/
def compileLinear (e : PolicyExpr) : Bytecode :=
  compileAcc e []

/-- Verified Optimizing Compiler pipeline: `PolicyExpr` -> `optimize` -> `compile`. -/
def compileOpt (e : PolicyExpr) : Bytecode :=
  compile (optimize e)

/-- Helper: Extract top boolean result from `execVM` (fail-closed to `false` on error). -/
@[inline] def runCompiledPolicy (env : EvalEnv) (code : Bytecode) : Bool :=
  match execVM env code [] with
  | none => false
  | some stk =>
      match stk with
      | [] => false
      | res :: rest =>
          match rest with
          | []     => res
          | _ :: _ => false

/-- Static JVM/eBPF-style stack-discipline checker for untrusted `PolicyVM` bytecode. -/
def checkStackDepth (depth : Nat) : Bytecode → Option Nat
  | [] => some depth
  | ins :: rest =>
      match ins with
      | .pushConst _ => checkStackDepth (depth + 1) rest
      | .loadTainted => checkStackDepth (depth + 1) rest
      | .loadHitl    => checkStackDepth (depth + 1) rest
      | .cmpTierEq _ => checkStackDepth (depth + 1) rest
      | .cmpTierGe _ => checkStackDepth (depth + 1) rest
      | .cmpCostLe _ => checkStackDepth (depth + 1) rest
      | .checkBudget => checkStackDepth (depth + 1) rest
      | .opNot =>
          match depth with
          | 0     => none
          | d + 1 => checkStackDepth (d + 1) rest
      | .opAnd =>
          match depth with
          | 0 => none
          | d1 + 1 =>
              match d1 with
              | 0     => none
              | d + 1 => checkStackDepth (d + 1) rest
      | .opOr =>
          match depth with
          | 0 => none
          | d1 + 1 =>
              match d1 with
              | 0     => none
              | d + 1 => checkStackDepth (d + 1) rest
      | .opImp =>
          match depth with
          | 0 => none
          | d1 + 1 =>
              match d1 with
              | 0     => none
              | d + 1 => checkStackDepth (d + 1) rest

/-- Static bytecode verifier: returns `true` iff executing from an empty stack never underflows
    and always terminates with a single boolean verdict on top of the stack. -/
def verifyBytecode (code : Bytecode) : Bool :=
  match checkStackDepth 0 code with
  | none => false
  | some d =>
      match d with
      | 0 => false
      | d1 + 1 =>
          match d1 with
          | 0     => true
          | _ + 1 => false

-- =============================================================================
-- Machine-Checked Compiler Correctness Proofs (ZERO `sorry`, ZERO `Classical.choice`!)
-- =============================================================================

private theorem asConst?_eq_some {e : PolicyExpr} {b : Bool} (h : e.asConst? = some b) :
    e = .const b := by
  cases e <;> cases h; rfl

private theorem asNot?_eq_some {e inner : PolicyExpr} (h : e.asNot? = some inner) :
    e = .not inner := by
  cases e <;> cases h; rfl

private theorem eval_mkNot (env : EvalEnv) (e : PolicyExpr) :
    evalPolicy env (mkNot e) = !(evalPolicy env e) := by
  unfold mkNot
  cases hc : e.asConst? with
  | some b =>
      have he := asConst?_eq_some hc
      subst he; rfl
  | none =>
      cases hn : e.asNot? with
      | some inner =>
          have he := asNot?_eq_some hn
          subst he
          simp only [evalPolicy]
          cases evalPolicy env inner <;> rfl
      | none => rfl

private theorem eval_mkAnd (env : EvalEnv) (l r : PolicyExpr) :
    evalPolicy env (mkAnd l r) = (evalPolicy env l && evalPolicy env r) := by
  unfold mkAnd
  cases hlc : l.asConst? with
  | some b =>
      have hl := asConst?_eq_some hlc
      subst hl
      cases b <;> simp [evalPolicy]
  | none =>
      cases hrc : r.asConst? with
      | some b =>
          have hr := asConst?_eq_some hrc
          subst hr
          cases b <;> simp [evalPolicy]
      | none =>
          by_cases hlr : l = r
          · simp only [hlr, ↓reduceIte]
            cases evalPolicy env r <;> rfl
          · simp only [hlr, ↓reduceIte]
            cases hln : l.asNot? with
            | some a =>
                have hl := asNot?_eq_some hln
                by_cases har : a = r
                · simp only [har, ↓reduceIte]
                  subst hl; subst har
                  simp only [evalPolicy]
                  cases evalPolicy env a <;> rfl
                · simp only [har, ↓reduceIte, evalPolicy]
            | none =>
                cases hrn : r.asNot? with
                | some b =>
                    have hr := asNot?_eq_some hrn
                    by_cases hlb : l = b
                    · simp only [hlb, ↓reduceIte]
                      subst hr; subst hlb
                      simp only [evalPolicy]
                      cases evalPolicy env l <;> rfl
                    · simp only [hlb, ↓reduceIte, evalPolicy]
                | none => rfl

private theorem eval_mkOr (env : EvalEnv) (l r : PolicyExpr) :
    evalPolicy env (mkOr l r) = (evalPolicy env l || evalPolicy env r) := by
  unfold mkOr
  cases hlc : l.asConst? with
  | some b =>
      have hl := asConst?_eq_some hlc
      subst hl
      cases b <;> simp [evalPolicy]
  | none =>
      cases hrc : r.asConst? with
      | some b =>
          have hr := asConst?_eq_some hrc
          subst hr
          cases b <;> simp [evalPolicy]
      | none =>
          by_cases hlr : l = r
          · simp only [hlr, ↓reduceIte]
            cases evalPolicy env r <;> rfl
          · simp only [hlr, ↓reduceIte]
            cases hln : l.asNot? with
            | some a =>
                have hl := asNot?_eq_some hln
                by_cases har : a = r
                · simp only [har, ↓reduceIte]
                  subst hl; subst har
                  simp only [evalPolicy]
                  cases evalPolicy env a <;> rfl
                · simp only [har, ↓reduceIte, evalPolicy]
            | none =>
                cases hrn : r.asNot? with
                | some b =>
                    have hr := asNot?_eq_some hrn
                    by_cases hlb : l = b
                    · simp only [hlb, ↓reduceIte]
                      subst hr; subst hlb
                      simp only [evalPolicy]
                      cases evalPolicy env l <;> rfl
                    · simp only [hlb, ↓reduceIte, evalPolicy]
                | none => rfl

private theorem eval_mkImplies (env : EvalEnv) (l r : PolicyExpr) :
    evalPolicy env (mkImplies l r) = (!(evalPolicy env l) || evalPolicy env r) := by
  unfold mkImplies
  cases hlc : l.asConst? with
  | some b =>
      have hl := asConst?_eq_some hlc
      subst hl
      cases b <;> simp [evalPolicy]
  | none =>
      cases hrc : r.asConst? with
      | some b =>
          have hr := asConst?_eq_some hrc
          subst hr
          cases b <;> simp [evalPolicy, eval_mkNot]
      | none =>
          by_cases hlr : l = r
          · simp only [hlr, ↓reduceIte, evalPolicy]
            cases evalPolicy env r <;> rfl
          · simp only [hlr, ↓reduceIte]
            cases hln : l.asNot? with
            | some a =>
                have hl := asNot?_eq_some hln
                by_cases har : a = r
                · simp only [har, ↓reduceIte]
                  subst hl; subst har
                  simp only [evalPolicy]
                  cases evalPolicy env a <;> rfl
                · simp only [har, ↓reduceIte, evalPolicy]
            | none =>
                cases hrn : r.asNot? with
                | some b =>
                    have hr := asNot?_eq_some hrn
                    by_cases hlb : l = b
                    · simp only [hlb, ↓reduceIte, eval_mkNot]
                      subst hr; subst hlb
                      simp only [evalPolicy]
                      cases evalPolicy env l <;> rfl
                    · simp only [hlb, ↓reduceIte, evalPolicy]
                | none => rfl

/-- Theorem 1 (Optimizer Soundness):
    For ALL environments `env` and ALL policy ASTs `e`, `optimize e` is semantically identical to `e`. -/
theorem optimize_sound (env : EvalEnv) (e : PolicyExpr) :
    evalPolicy env (optimize e) = evalPolicy env e := by
  induction e with
  | const b        => rfl
  | isTainted      => rfl
  | hasHitl        => rfl
  | tierEq t       => rfl
  | tierGe t       =>
      cases t with
      | t0Read  => exact (Tier.ge_t0Read env.tier).symm
      | t1Draft => rfl
      | t2Write => rfl
      | t3Irrev => rfl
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

-- =============================================================================
-- Linear O(n) Codegen Equivalence, Static Bytecode Verifier & Two-Room VM Safety
-- =============================================================================

/-- Theorem (Linear Codegen Equivalence):
    The $O(n)$ difference-list compiler `compileAcc` emits bit-for-bit identical bytecode to `compile`. -/
theorem compileAcc_eq_append (e : PolicyExpr) (acc : Bytecode) :
    compileAcc e acc = compile e ++ acc := by
  induction e generalizing acc with
  | const b | isTainted | hasHitl | tierEq _ | tierGe _ | costLe _ | budgetOk => rfl
  | not e ih =>
      simp only [compileAcc, compile, ih, List.append_assoc, List.singleton_append]
  | and e₁ e₂ ih₁ ih₂ =>
      simp only [compileAcc, compile, ih₁, ih₂, List.append_assoc, List.singleton_append]
  | or e₁ e₂ ih₁ ih₂ =>
      simp only [compileAcc, compile, ih₁, ih₂, List.append_assoc, List.singleton_append]
  | implies e₁ e₂ ih₁ ih₂ =>
      simp only [compileAcc, compile, ih₁, ih₂, List.append_assoc, List.singleton_append]

/-- Theorem: `compileLinear e = compile e` for ALL policy ASTs `e`. -/
theorem compileLinear_eq_compile (e : PolicyExpr) : compileLinear e = compile e := by
  unfold compileLinear
  rw [compileAcc_eq_append, List.append_nil]

/-- Kernel-verified runtime substitution: replace quadratic `compile` with linear `compileLinear`. -/
@[csimp] theorem compile_eq_compileLinear : @compile = @compileLinear := by
  funext e
  exact (compileLinear_eq_compile e).symm

/-- Lemma: Static stack-depth analysis composes over bytecode concatenation. -/
theorem checkStackDepth_append (c₁ c₂ : Bytecode) (d : Nat) :
    checkStackDepth d (c₁ ++ c₂) =
      match checkStackDepth d c₁ with
      | none    => none
      | some d' => checkStackDepth d' c₂ := by
  induction c₁ generalizing d with
  | nil => rfl
  | cons ins rest ih =>
      cases ins with
      | pushConst _ | loadTainted | loadHitl | cmpTierEq _ | cmpTierGe _ | cmpCostLe _ | checkBudget =>
          exact ih (d + 1)
      | opNot =>
          cases d with
          | zero => rfl
          | succ k => exact ih (k + 1)
      | opAnd | opOr | opImp =>
          cases d with
          | zero => rfl
          | succ k =>
              cases k with
              | zero => rfl
              | succ m => exact ih (m + 1)

/-- Theorem (Static Bytecode Stack-Discipline Soundness):
    If `checkStackDepth stk.length code = some d`, then for ALL environments `env`,
    `execVM env code stk` ALWAYS succeeds without underflow and leaves a stack of exact depth `d`. -/
theorem checkStackDepth_sound (env : EvalEnv) (code : Bytecode) (stk : List Bool) (d : Nat)
    (h : checkStackDepth stk.length code = some d) :
    ∃ stk', execVM env code stk = some stk' ∧ stk'.length = d := by
  induction code generalizing stk with
  | nil =>
      simp only [checkStackDepth, Option.some.injEq] at h
      exact ⟨stk, rfl, h⟩
  | cons ins rest ih =>
      cases ins with
      | pushConst _ | loadTainted | loadHitl | cmpTierEq _ | cmpTierGe _ | cmpCostLe _ | checkBudget =>
          simp only [checkStackDepth] at h
          simp only [execVM, execInstr]
          exact ih _ h
      | opNot =>
          cases stk with
          | nil =>
              simp [checkStackDepth] at h
          | cons x s =>
              simp only [List.length_cons, checkStackDepth] at h
              simp only [execVM, execInstr]
              exact ih ((!x) :: s) h
      | opAnd =>
          cases stk with
          | nil => simp [checkStackDepth] at h
          | cons y s1 =>
              cases s1 with
              | nil => simp [checkStackDepth] at h
              | cons x s =>
                  simp only [List.length_cons, checkStackDepth] at h
                  simp only [execVM, execInstr]
                  exact ih ((x && y) :: s) h
      | opOr =>
          cases stk with
          | nil => simp [checkStackDepth] at h
          | cons y s1 =>
              cases s1 with
              | nil => simp [checkStackDepth] at h
              | cons x s =>
                  simp only [List.length_cons, checkStackDepth] at h
                  simp only [execVM, execInstr]
                  exact ih ((x || y) :: s) h
      | opImp =>
          cases stk with
          | nil => simp [checkStackDepth] at h
          | cons y s1 =>
              cases s1 with
              | nil => simp [checkStackDepth] at h
              | cons x s =>
                  simp only [List.length_cons, checkStackDepth] at h
                  simp only [execVM, execInstr]
                  exact ih (((!x) || y) :: s) h

/-- Theorem (Untrusted Bytecode Verifier Soundness):
    ANY bytecode passing `verifyBytecode` executes cleanly to a single boolean verdict on ALL inputs. -/
theorem verifyBytecode_sound (code : Bytecode) (hv : verifyBytecode code = true) (env : EvalEnv) :
    ∃ res : Bool, execVM env code [] = some [res] := by
  unfold verifyBytecode at hv
  cases hchk : checkStackDepth 0 code with
  | none =>
      rw [hchk] at hv
      exact Bool.noConfusion hv
  | some d =>
      rw [hchk] at hv
      cases d with
      | zero => exact Bool.noConfusion hv
      | succ d1 =>
          cases d1 with
          | zero =>
              have ⟨stk', hexec, hlen⟩ := checkStackDepth_sound env code [] 1 hchk
              cases stk' with
              | nil => cases hlen
              | cons b tail =>
                  cases tail with
                  | nil => exact ⟨b, hexec⟩
                  | cons _ _ => exact Nat.noConfusion (Nat.succ.inj hlen)
          | succ _ => exact Bool.noConfusion hv

/-- Lemma: Compiling any `PolicyExpr` increases stack height by exactly `+1` without underflow. -/
theorem compile_checkStackDepth (e : PolicyExpr) (d : Nat) :
    checkStackDepth d (compile e) = some (d + 1) := by
  induction e generalizing d with
  | const _ | isTainted | hasHitl | tierEq _ | tierGe _ | costLe _ | budgetOk => rfl
  | not e ih =>
      simp only [compile, checkStackDepth_append, ih, checkStackDepth]
  | and e₁ e₂ ih₁ ih₂ =>
      simp only [compile, checkStackDepth_append, ih₁, ih₂, checkStackDepth]
  | or e₁ e₂ ih₁ ih₂ =>
      simp only [compile, checkStackDepth_append, ih₁, ih₂, checkStackDepth]
  | implies e₁ e₂ ih₁ ih₂ =>
      simp only [compile, checkStackDepth_append, ih₁, ih₂, checkStackDepth]

/-- Theorem (Compiler Output Always Passes Static Bytecode Verifier):
    Every bytecode program emitted by `compileOpt e` satisfies `verifyBytecode (compileOpt e) = true`. -/
theorem compileOpt_verifyBytecode (e : PolicyExpr) :
    verifyBytecode (compileOpt e) = true := by
  unfold verifyBytecode compileOpt
  rw [compile_checkStackDepth]

/-- End-to-end Two-Room Airlock + Compiled `PolicyVM` single-step transition. -/
def twoRoomVmStep (s : AgentState) (raw : RawUntrustedInput) : AgentState :=
  match airlockParse raw with
  | none     => { s with blockedCount := s.blockedCount + 1 }
  | some sig => vmStep s sig.action

/-- Execute an arbitrarily long sequence of untrusted Room-1 inputs through Airlock + Compiled `PolicyVM`. -/
def runTwoRoomVmTrace (s : AgentState) : List RawUntrustedInput → AgentState
  | []          => s
  | raw :: rest => runTwoRoomVmTrace (twoRoomVmStep s raw) rest

/-- Theorem: Single Two-Room Compiled VM step is mathematically identical to `twoRoomStep`. -/
theorem twoRoomVmStep_eq_twoRoomStep (s : AgentState) (raw : RawUntrustedInput) :
    twoRoomVmStep s raw = twoRoomStep s raw := by
  unfold twoRoomVmStep twoRoomStep
  cases airlockParse raw with
  | none     => rfl
  | some sig => exact vmStep_eq_step s sig.action

/-- Theorem (End-to-End Unbounded Safety of Room-1 Airlock + Room-2 Compiled PolicyVM):
    ANY arbitrarily long trace of hostile Room-1 inputs executed by the compiled `PolicyVM`
    unconditionally preserves `SafeState` and exact budget conservation! -/
theorem runTwoRoomVmTrace_preserves_safeState (cap : Nat) (trace : List RawUntrustedInput) :
    SafeState (runTwoRoomVmTrace (AgentState.initial cap) trace) := by
  have heq : ∀ s t, runTwoRoomVmTrace s t = runTwoRoomTrace s t := by
    intro s t
    induction t generalizing s with
    | nil => rfl
    | cons raw rest ih =>
        simp only [runTwoRoomVmTrace, runTwoRoomTrace, twoRoomVmStep_eq_twoRoomStep]
        exact ih (twoRoomStep s raw)
  rw [heq]
  exact runTwoRoomTrace_preserves_safeState (AgentState.initial cap) trace (safeState_initial cap)

/-- Corollary (End-to-End Unbounded Budget Conservation for Airlock + Compiled PolicyVM). -/
theorem runTwoRoomVmTrace_budget_unbypassable (cap : Nat) (trace : List RawUntrustedInput) :
    (runTwoRoomVmTrace (AgentState.initial cap) trace).cumSpend ≤ cap := by
  have heq : ∀ s t, runTwoRoomVmTrace s t = runTwoRoomTrace s t := by
    intro s t
    induction t generalizing s with
    | nil => rfl
    | cons raw rest ih =>
        simp only [runTwoRoomVmTrace, runTwoRoomTrace, twoRoomVmStep_eq_twoRoomStep]
        exact ih (twoRoomStep s raw)
  rw [heq]
  exact runTwoRoomTrace_budget_unbypassable cap trace

/-- Theorem (End-to-End Two-Room Compiled VM Trace Equivalence):
    Running any multi-turn untrusted input trace through the compiled `PolicyVM` produces the
    exact same `AgentState` as the verified reference monitor `runTwoRoomTrace`. -/
theorem runTwoRoomVmTrace_eq_runTwoRoomTrace (s : AgentState) (trace : List RawUntrustedInput) :
    runTwoRoomVmTrace s trace = runTwoRoomTrace s trace := by
  induction trace generalizing s with
  | nil => rfl
  | cons raw rest ih =>
      simp only [runTwoRoomVmTrace, runTwoRoomTrace, twoRoomVmStep_eq_twoRoomStep]
      exact ih (twoRoomStep s raw)

/-- Theorem (End-to-End Two-Room Compiled VM Sticky Taint Monotonicity). -/
theorem runTwoRoomVmTrace_taint_monotone (s : AgentState) (trace : List RawUntrustedInput)
    (ht : s.contextTaint = .tainted) :
    (runTwoRoomVmTrace s trace).contextTaint = .tainted := by
  rw [runTwoRoomVmTrace_eq_runTwoRoomTrace]
  exact runTwoRoomTrace_taint_monotone s trace ht

/-- Theorem (End-to-End Two-Room Compiled VM Event Conservation). -/
theorem runTwoRoomVmTrace_event_conservation (s : AgentState) (trace : List RawUntrustedInput) :
    (runTwoRoomVmTrace s trace).committedLog.length + (runTwoRoomVmTrace s trace).blockedCount =
      s.committedLog.length + s.blockedCount + trace.length := by
  rw [runTwoRoomVmTrace_eq_runTwoRoomTrace]
  exact runTwoRoomTrace_event_conservation s trace

/-- Theorem (END-TO-END TWO-ROOM COMPILED VM RELATIONAL NON-INTERFERENCE):
    Simultaneously modifying BOTH `secretPayload` AND free-text `untrustedRemarks` across ANY
    multi-turn untrusted input trace executed by the compiled `PolicyVM` produces mathematically
    identical `LowEquivState` and pointwise low-equivalent `committedLog`! -/
theorem twoRoomVm_noninterference {s₁ s₂ : AgentState} {t₁ t₂ : List RawUntrustedInput}
    (hs : LowEquivState s₁ s₂)
    (hlog : LowEquivTrace s₁.committedLog s₂.committedLog)
    (ht : LowEquivRawTrace t₁ t₂) :
    LowEquivState (runTwoRoomVmTrace s₁ t₁) (runTwoRoomVmTrace s₂ t₂) ∧
    LowEquivTrace (runTwoRoomVmTrace s₁ t₁).committedLog (runTwoRoomVmTrace s₂ t₂).committedLog := by
  rw [runTwoRoomVmTrace_eq_runTwoRoomTrace, runTwoRoomVmTrace_eq_runTwoRoomTrace]
  exact twoRoom_noninterference hs hlog ht

end ProofGate
