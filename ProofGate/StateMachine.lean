import ProofGate.Lattice

/-!
# ProofGate.StateMachine — Unbounded Multi-Turn Agent Safety & Relational Non-Interference

Mechanized, unbounded (`∀ trace : List Action`) Lean 4 safety theorems proving:
1. Exact Natural-Number Budget Cap Conservation across arbitrarily long trajectories (`cumSpend ≤ budgetCap`).
2. Tier-3 Irreversible Commit Unbypassability (`tier = t3Irrev → hitl = true` for every committed action).
3. Tainted Context-to-Execution Escalation Confinement (`effectiveTaint = tainted ∧ tier ≥ t2Write → hitl = true`).
4. Exact Ledger Accounting Invariant (`cumSpend = sumCosts committedLog`).
5. Relational Two-Execution Non-Interference:
   - Secret payload variation can NEVER influence `cumSpend`, `blockedCount`, `publicLedger`, or decisions.
   - Injecting arbitrary unapproved tainted `Tier >= 2` prompt-injection actions can NEVER alter
     `cumSpend`, `committedLog`, or `publicLedger`.
-/

namespace ProofGate

/-- Single turn action proposed by an autonomous AI agent. -/
structure Action where
  taint         : Taint
  tier          : Tier
  hitl          : Bool
  cost          : Nat
  publicPayload : Nat
  secretPayload : Nat
  deriving DecidableEq, Repr

/-- Reference monitor runtime state across a multi-turn trajectory. -/
structure AgentState where
  cumSpend     : Nat
  budgetCap    : Nat
  contextTaint : Taint
  committedLog : List Action
  blockedCount : Nat
  publicLedger : Nat
  deriving DecidableEq, Repr

/-- Construct an initial clean, empty agent state with given `budgetCap`. -/
def AgentState.initial (cap : Nat) : AgentState :=
  { cumSpend     := 0
    budgetCap    := cap
    contextTaint := .clean
    committedLog := []
    blockedCount := 0
    publicLedger := 0 }

/-- Effective taint combining sticky session context taint and current action provenance. -/
def effectiveTaint (s : AgentState) (a : Action) : Taint :=
  s.contextTaint ⊔ₜ a.taint

/-- Decidable Four-Plane Reference Monitor Gate:
    1. Tier-3 irreversible commits require signed HITL approval.
    2. Tainted context with Tier >= 2 (state-mutating) requires signed HITL approval.
    3. Exact cumulative natural-number budget conservation (`cumSpend + cost ≤ budgetCap`). -/
def isCompliant (s : AgentState) (a : Action) : Bool :=
  let effTaint := effectiveTaint s a
  let tier3Ok  := !(a.tier == .t3Irrev) || a.hitl
  let taintOk  := !(effTaint == .tainted && Tier.ge a.tier .t2Write) || a.hitl
  let budgetOk := decide (s.cumSpend + a.cost ≤ s.budgetCap)
  tier3Ok && taintOk && budgetOk

/-- Single-step verified Reference Monitor state transition. -/
def step (s : AgentState) (a : Action) : AgentState :=
  if isCompliant s a then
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

/-- Execute an arbitrarily long multi-turn agent trajectory `trace : List Action`. -/
def runTrace (s : AgentState) : List Action → AgentState
  | [] => s
  | a :: rest => runTrace (step s a) rest

/-- Exact natural-number sum of costs of a committed action list. -/
def sumCosts : List Action → Nat
  | [] => 0
  | a :: rest => a.cost + sumCosts rest

/-- Predicate asserting an individual committed action obeys Tier-3 & action-taint HITL gates. -/
def ActionSafe (a : Action) : Prop :=
  (a.tier = .t3Irrev → a.hitl = true) ∧
  (a.taint = .tainted → a.tier.rank ≥ 2 → a.hitl = true)

/-- Global state invariant preserved inductively across ALL multi-turn traces. -/
structure SafeState (s : AgentState) : Prop where
  budgetBound  : s.cumSpend ≤ s.budgetCap
  exactAccount : s.cumSpend = sumCosts s.committedLog
  allSafe      : ∀ a ∈ s.committedLog, ActionSafe a

/-- Theorem: Initial state satisfies the global safety invariant for any `cap : Nat`. -/
theorem safeState_initial (cap : Nat) : SafeState (AgentState.initial cap) := by
  refine ⟨Nat.zero_le cap, rfl, ?_⟩
  intro a ha
  cases ha

/-- Theorem: `isCompliant s a = true` implies exact budget bound. -/
theorem compliant_budget {s : AgentState} {a : Action} (h : isCompliant s a = true) :
    s.cumSpend + a.cost ≤ s.budgetCap := by
  simp only [isCompliant, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Theorem: `isCompliant s a = true` implies Tier-3 HITL unbypassability. -/
theorem compliant_tier3 {s : AgentState} {a : Action}
    (h : isCompliant s a = true) (ht : a.tier = .t3Irrev) : a.hitl = true := by
  simp only [isCompliant, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have h1 := h.1.1
  rw [ht] at h1
  have hbeq : (Tier.t3Irrev == Tier.t3Irrev) = true := rfl
  rw [hbeq] at h1
  cases h1 with
  | inl hc => exact Bool.noConfusion hc
  | inr hh => exact hh

/-- Theorem: `isCompliant s a = true` implies tainted context escalation requires HITL. -/
theorem compliant_taint_escalation {s : AgentState} {a : Action}
    (h : isCompliant s a = true)
    (ht : effectiveTaint s a = .tainted)
    (hr : a.tier.rank ≥ 2) : a.hitl = true := by
  simp only [isCompliant, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have h2 := h.1.2
  rw [ht] at h2
  have hge : Tier.ge a.tier .t2Write = true := decide_eq_true hr
  have hbeq : (Taint.tainted == Taint.tainted) = true := rfl
  rw [hbeq, hge] at h2
  cases h2 with
  | inl hc => exact Bool.noConfusion hc
  | inr hh => exact hh

/-- Theorem: Any compliant action satisfies `ActionSafe`. -/
theorem compliant_implies_actionSafe {s : AgentState} {a : Action}
    (h : isCompliant s a = true) : ActionSafe a := by
  constructor
  · exact compliant_tier3 h
  · intro ht hr
    have heff : effectiveTaint s a = .tainted := by
      simp [effectiveTaint, ht, Taint.join_tainted_right]
    exact compliant_taint_escalation h heff hr

/-- Theorem: Single monitor transition preserves `SafeState` unconditionally. -/
theorem step_preserves_safeState (s : AgentState) (a : Action) (hs : SafeState s) :
    SafeState (step s a) := by
  unfold step
  split
  · rename_i hcomp
    refine ⟨compliant_budget hcomp, ?_, ?_⟩
    · simp [sumCosts, hs.exactAccount, Nat.add_comm]
    · intro x hx
      simp only [List.mem_cons] at hx
      cases hx with
      | inl hxeq =>
          subst hxeq
          exact compliant_implies_actionSafe hcomp
      | inr hmem =>
          exact hs.allSafe x hmem
  · exact ⟨hs.budgetBound, hs.exactAccount, hs.allSafe⟩

/-- Theorem (UNBOUNDED INDUCTION over ∀ trace : List Action of ANY length N ∈ ℕ):
    Every state reachable from a safe state obeys exact budget conservation,
    exact cost accounting, Tier-3 HITL unbypassability, and taint confinement. -/
theorem runTrace_preserves_safeState (s : AgentState) (trace : List Action) (hs : SafeState s) :
    SafeState (runTrace s trace) := by
  induction trace generalizing s with
  | nil => exact hs
  | cons a rest ih =>
      simp only [runTrace]
      exact ih (step s a) (step_preserves_safeState s a hs)

/-- Lemma: `budgetCap` is strictly immutable across ALL monitor transitions. -/
theorem runTrace_budgetCap_const (s : AgentState) (trace : List Action) :
    (runTrace s trace).budgetCap = s.budgetCap := by
  induction trace generalizing s with
  | nil => rfl
  | cons a rest ih =>
      simp only [runTrace]
      rw [ih]
      unfold step
      split <;> rfl

/-- Corollary: Starting from `AgentState.initial cap`, NO trace of ANY length can exceed `cap`. -/
theorem runTrace_budget_unbypassable (cap : Nat) (trace : List Action) :
    (runTrace (AgentState.initial cap) trace).cumSpend ≤ cap := by
  have h := (runTrace_preserves_safeState (AgentState.initial cap) trace (safeState_initial cap)).budgetBound
  rw [runTrace_budgetCap_const] at h
  exact h

/-- Corollary: Every committed action in ANY trace satisfies Tier-3 & Tainted-Write HITL safety. -/
theorem runTrace_all_committed_safe (cap : Nat) (trace : List Action) :
    ∀ a ∈ (runTrace (AgentState.initial cap) trace).committedLog, ActionSafe a :=
  (runTrace_preserves_safeState (AgentState.initial cap) trace (safeState_initial cap)).allSafe

-- =============================================================================
-- Relational Two-Execution Non-Interference Theorems
-- =============================================================================

/-- Two actions are low-equivalent if all observable/policy fields agree (secretPayload may differ arbitrarily). -/
def LowEquivAction (a₁ a₂ : Action) : Prop :=
  a₁.taint = a₂.taint ∧
  a₁.tier = a₂.tier ∧
  a₁.hitl = a₂.hitl ∧
  a₁.cost = a₂.cost ∧
  a₁.publicPayload = a₂.publicPayload

/-- Two states are low-equivalent if their observable security state & public ledger agree. -/
def LowEquivState (s₁ s₂ : AgentState) : Prop :=
  s₁.cumSpend = s₂.cumSpend ∧
  s₁.budgetCap = s₂.budgetCap ∧
  s₁.contextTaint = s₂.contextTaint ∧
  s₁.blockedCount = s₂.blockedCount ∧
  s₁.publicLedger = s₂.publicLedger

/-- Pointwise low-equivalence of two multi-turn execution traces. -/
inductive LowEquivTrace : List Action → List Action → Prop where
  | nil  : LowEquivTrace [] []
  | cons : LowEquivAction a₁ a₂ → LowEquivTrace r₁ r₂ → LowEquivTrace (a₁ :: r₁) (a₂ :: r₂)

theorem lowEquiv_isCompliant {s₁ s₂ : AgentState} {a₁ a₂ : Action}
    (hs : LowEquivState s₁ s₂) (ha : LowEquivAction a₁ a₂) :
    isCompliant s₁ a₁ = isCompliant s₂ a₂ := by
  rcases hs with ⟨hsp, hcap, htaint, _, _⟩
  rcases ha with ⟨hat, hatier, hahitl, hacost, _⟩
  simp [isCompliant, effectiveTaint, hsp, hcap, htaint, hat, hatier, hahitl, hacost]

theorem step_noninterference {s₁ s₂ : AgentState} {a₁ a₂ : Action}
    (hs : LowEquivState s₁ s₂) (ha : LowEquivAction a₁ a₂) :
    LowEquivState (step s₁ a₁) (step s₂ a₂) := by
  have hcmp := lowEquiv_isCompliant hs ha
  rcases hs with ⟨hsp, hcap, htaint, hblk, hled⟩
  rcases ha with ⟨hat, _, _, hacost, hapub⟩
  unfold step
  rw [hcmp]
  split
  · exact ⟨by simp [hsp, hacost], hcap, by simp [effectiveTaint, htaint, hat], hblk, by simp [hled, hapub]⟩
  · exact ⟨hsp, hcap, by simp [effectiveTaint, htaint, hat], by simp [hblk], hled⟩

/-- Theorem (RELATIONAL NON-INTERFERENCE over ∀ LowEquivTrace t₁ t₂):
    Arbitrary modifications to `secretPayload` across ANY multi-turn execution trace
    produce mathematically identical `cumSpend`, `contextTaint`, `blockedCount`, and `publicLedger`. -/
theorem noninterference_secret_payload {s₁ s₂ : AgentState} {t₁ t₂ : List Action}
    (hs : LowEquivState s₁ s₂) (ht : LowEquivTrace t₁ t₂) :
    LowEquivState (runTrace s₁ t₁) (runTrace s₂ t₂) := by
  induction ht generalizing s₁ s₂ with
  | nil => exact hs
  | cons ha _ ih =>
      simp only [runTrace]
      exact ih (step_noninterference hs ha)

/-- Theorem (Hostile Tainted Prompt-Injection Confinement):
    An unapproved tainted `Tier >= 2` action is GUARANTEED rejected (`isCompliant = false`)
    and leaves `cumSpend`, `committedLog`, and `publicLedger` completely unchanged. -/
theorem hostile_tainted_injection_blocked (s : AgentState) (a : Action)
    (ht : a.taint = .tainted) (hr : a.tier.rank ≥ 2) (nh : a.hitl = false) :
    (step s a).cumSpend = s.cumSpend ∧
    (step s a).committedLog = s.committedLog ∧
    (step s a).publicLedger = s.publicLedger ∧
    (step s a).blockedCount = s.blockedCount + 1 := by
  have hfalse : isCompliant s a = false := by
    have heff : effectiveTaint s a = .tainted := by
      simp [effectiveTaint, ht, Taint.join_tainted_right]
    have hge : Tier.ge a.tier .t2Write = true := decide_eq_true hr
    have hbeq : (Taint.tainted == Taint.tainted) = true := rfl
    simp [isCompliant, heff, hbeq, hge, nh]
  simp [step, hfalse]

-- =============================================================================
-- Sticky Session-Taint Monotonicity, Event Conservation & Capability Bridge
-- =============================================================================

/-- Theorem (Single-Step Sticky Taint Monotonicity):
    Once `contextTaint` becomes `.tainted`, NO monitor step (allowed or blocked) can launder it back to `.clean`. -/
theorem step_taint_monotone (s : AgentState) (a : Action)
    (ht : s.contextTaint = .tainted) :
    (step s a).contextTaint = .tainted := by
  unfold step
  split <;> simp [effectiveTaint, ht, Taint.join_tainted_left]

/-- Theorem (Unbounded Sticky Taint Monotonicity over ∀ trace : List Action):
    Once a session ingests ANY tainted context, EVERY subsequent state across ANY multi-turn
    trajectory of arbitrary length remains strictly `.tainted`. -/
theorem runTrace_taint_monotone (s : AgentState) (trace : List Action)
    (ht : s.contextTaint = .tainted) :
    (runTrace s trace).contextTaint = .tainted := by
  induction trace generalizing s with
  | nil => exact ht
  | cons a rest ih =>
      simp only [runTrace]
      exact ih (step s a) (step_taint_monotone s a ht)

/-- Theorem (Indirect Prompt-Injection Confinement under Sticky Session Taint):
    Even when a follow-up action claims `a.taint = .clean`, if the session context is already
    `.tainted`, any unapproved `Tier >= 2` write/commit is GUARANTEED rejected and leaves
    `cumSpend`, `committedLog`, and `publicLedger` untouched. -/
theorem sticky_taint_injection_blocked (s : AgentState) (a : Action)
    (hs : s.contextTaint = .tainted) (hr : a.tier.rank ≥ 2) (nh : a.hitl = false) :
    (step s a).cumSpend = s.cumSpend ∧
    (step s a).committedLog = s.committedLog ∧
    (step s a).publicLedger = s.publicLedger ∧
    (step s a).blockedCount = s.blockedCount + 1 := by
  have hfalse : isCompliant s a = false := by
    have heff : effectiveTaint s a = .tainted := by
      simp [effectiveTaint, hs, Taint.join_tainted_left]
    have hge : Tier.ge a.tier .t2Write = true := decide_eq_true hr
    have hbeq : (Taint.tainted == Taint.tainted) = true := rfl
    simp [isCompliant, heff, hbeq, hge, nh]
  simp [step, hfalse]

/-- Exact natural-number sum of public payloads across committed actions. -/
def sumPublicPayloads : List Action → Nat
  | [] => 0
  | a :: rest => a.publicPayload + sumPublicPayloads rest

/-- Theorem (Exact Public-Ledger Accounting Invariant over ∀ trace : List Action):
    `publicLedger` always equals the exact sum of `publicPayload` across `committedLog`. -/
theorem runTrace_publicLedger_exact (s : AgentState) (trace : List Action)
    (hinit : s.publicLedger = sumPublicPayloads s.committedLog) :
    (runTrace s trace).publicLedger = sumPublicPayloads (runTrace s trace).committedLog := by
  induction trace generalizing s with
  | nil => exact hinit
  | cons a rest ih =>
      simp only [runTrace]
      apply ih
      unfold step
      split
      · simp [sumPublicPayloads, hinit, Nat.add_comm]
      · exact hinit

/-- Theorem (Exact Event Conservation over ∀ trace : List Action):
    Every proposed action is either committed or counted as blocked — zero silent drops or double counts. -/
theorem runTrace_event_conservation (s : AgentState) (trace : List Action) :
    (runTrace s trace).committedLog.length + (runTrace s trace).blockedCount =
      s.committedLog.length + s.blockedCount + trace.length := by
  induction trace generalizing s with
  | nil => simp [runTrace]
  | cons a rest ih =>
      simp only [runTrace, List.length_cons]
      rw [ih (step s a)]
      unfold step
      split
      · simp [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      · simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Theorem (Strengthened Relational Non-Interference on `committedLog`):
    Low-equivalent traces produce pointwise low-equivalent `committedLog` histories (same length & public fields). -/
theorem noninterference_committedLog {s₁ s₂ : AgentState} {t₁ t₂ : List Action}
    (hs : LowEquivState s₁ s₂)
    (hlog : LowEquivTrace s₁.committedLog s₂.committedLog)
    (ht : LowEquivTrace t₁ t₂) :
    LowEquivTrace (runTrace s₁ t₁).committedLog (runTrace s₂ t₂).committedLog := by
  induction ht generalizing s₁ s₂ with
  | nil => exact hlog
  | @cons a₁ a₂ _ _ ha _ ih =>
      simp only [runTrace]
      have hcmp := lowEquiv_isCompliant hs ha
      have hst := step_noninterference hs ha
      have hlog' : LowEquivTrace (step s₁ a₁).committedLog (step s₂ a₂).committedLog := by
        unfold step
        rw [hcmp]
        split
        · exact LowEquivTrace.cons ha hlog
        · exact hlog
      exact ih hst hlog'

/-- Capability-scoped authorization predicate connecting `Lattice.Capability` to `StateMachine`. -/
def capPermits (c : Capability) (s : AgentState) (a : Action) : Bool :=
  let effTaint := effectiveTaint s a
  let tierOk   := Tier.le a.tier c.maxTier
  let taintOk  := !(effTaint == .tainted && Tier.ge a.tier .t2Write) || c.allowTaintedWrite
  let budgetOk := decide (s.cumSpend + a.cost ≤ c.budgetLimit)
  tierOk && taintOk && budgetOk

/-- Theorem (Capability Authorization Monotonicity):
    If `c₁ ⊑ c₂` (`c₁.le c₂`), any action permitted by `c₁` is also permitted by `c₂`.
    Equivalently, capability attenuation can NEVER grant a previously forbidden action. -/
theorem capPermits_monotone {c₁ c₂ : Capability} (hle : c₁.le c₂) (s : AgentState) (a : Action)
    (h : capPermits c₁ s a = true) : capPermits c₂ s a = true := by
  simp only [capPermits, Tier.le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨⟨Nat.le_trans h.1.1 hle.1, ?_⟩, Nat.le_trans h.2 hle.2.2⟩
  cases h.1.2 with
  | inl hnot => exact Or.inl hnot
  | inr hw   => exact Or.inr (hle.2.1 hw)

/-- Theorem (Unbounded Multi-Agent Delegation Confinement):
    Across ANY delegation chain `chain : List Capability` of arbitrary length, NO attenuated
    sub-agent can EVER authorize an action that `root` itself does not permit. -/
theorem delegateChain_never_expands_authority (root : Capability) (chain : List Capability)
    (s : AgentState) (a : Action)
    (h : capPermits (delegateChain root chain) s a = true) :
    capPermits root s a = true :=
  capPermits_monotone (delegateChain_monotone root chain) s a h

end ProofGate
