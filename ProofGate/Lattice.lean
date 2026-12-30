/-!
# ProofGate.Lattice — Dual Information-Flow Lattice & Multi-Agent Capability Semilattice

Mechanized, zero-`sorry`, zero-custom-axiom proofs in Lean 4 establishing:
1. `Taint` forms a commutative, associative, idempotent bounded join-semilattice (`clean ≤ tainted`).
2. `Tier` forms a total order over the Four-Tier Commit Ladder (`t0Read < t1Draft < t2Write < t3Irrev`).
3. Multi-agent `Capability` attenuation forms a monotone meet-semilattice:
   no delegation chain of arbitrary length `k : Nat` can EVER escalate `maxTier`,
   increase `budgetLimit`, or launder `allowTaintedWrite = false` back to `true`.
-/

namespace ProofGate

/-- Information-flow provenance taint label (`clean ≤ tainted`). -/
inductive Taint where
  | clean
  | tainted
  deriving DecidableEq, Repr, BEq

namespace Taint

def join : Taint → Taint → Taint
  | .clean, t => t
  | .tainted, _ => .tainted

def le : Taint → Taint → Bool
  | .clean, _ => true
  | .tainted, .tainted => true
  | .tainted, .clean => false

infixl:65 " ⊔ₜ " => Taint.join

theorem join_comm (a b : Taint) : (a ⊔ₜ b) = (b ⊔ₜ a) := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : Taint) : ((a ⊔ₜ b) ⊔ₜ c) = (a ⊔ₜ (b ⊔ₜ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_idem (a : Taint) : (a ⊔ₜ a) = a := by
  cases a <;> rfl

theorem join_tainted_left (a : Taint) : (.tainted ⊔ₜ a) = .tainted := by
  cases a <;> rfl

theorem join_tainted_right (a : Taint) : (a ⊔ₜ .tainted) = .tainted := by
  cases a <;> rfl

theorem le_join_left (a b : Taint) : le a (a ⊔ₜ b) = true := by
  cases a <;> cases b <;> rfl

theorem le_join_right (a b : Taint) : le b (a ⊔ₜ b) = true := by
  cases a <;> cases b <;> rfl

theorem join_clean_iff (a b : Taint) : (a ⊔ₜ b) = .clean ↔ a = .clean ∧ b = .clean := by
  cases a <;> cases b <;> simp [join]

end Taint

/-- Four-Tier Commit Ladder capability levels (`t0Read < t1Draft < t2Write < t3Irrev`). -/
inductive Tier where
  | t0Read
  | t1Draft
  | t2Write
  | t3Irrev
  deriving DecidableEq, Repr, BEq

namespace Tier

def rank : Tier → Nat
  | .t0Read  => 0
  | .t1Draft => 1
  | .t2Write => 2
  | .t3Irrev => 3

def fromNat? : Nat → Option Tier
  | 0 => some .t0Read
  | 1 => some .t1Draft
  | 2 => some .t2Write
  | 3 => some .t3Irrev
  | _ => none

def le (a b : Tier) : Bool := decide (a.rank ≤ b.rank)
def ge (a b : Tier) : Bool := decide (b.rank ≤ a.rank)

def meet (a b : Tier) : Tier :=
  if a.rank ≤ b.rank then a else b

theorem rank_injective {a b : Tier} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp [rank] at h <;> rfl

theorem rank_le_three (t : Tier) : t.rank ≤ 3 := by
  cases t <;> decide

theorem meet_le_left (a b : Tier) : (meet a b).rank ≤ a.rank := by
  cases a <;> cases b <;> decide

theorem meet_le_right (a b : Tier) : (meet a b).rank ≤ b.rank := by
  cases a <;> cases b <;> decide

theorem meet_comm (a b : Tier) : meet a b = meet b a := by
  cases a <;> cases b <;> rfl

theorem meet_assoc (a b c : Tier) : meet (meet a b) c = meet a (meet b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meet_idem (a : Tier) : meet a a = a := by
  cases a <;> rfl

theorem fromNat?_rank (t : Tier) : fromNat? t.rank = some t := by
  cases t <;> rfl

theorem le_refl (t : Tier) : le t t = true := by
  cases t <;> rfl

theorem le_trans {a b c : Tier} (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact Bool.noConfusion hab | exact Bool.noConfusion hbc

theorem ge_t0Read (t : Tier) : ge t .t0Read = true := by
  cases t <;> rfl

end Tier

/-- Delegatable agent capability token subject to strict monotonic attenuation. -/
structure Capability where
  maxTier           : Tier
  allowTaintedWrite : Bool
  budgetLimit       : Nat
  deriving DecidableEq, Repr

/-- Monotonic capability attenuation: child receives the greatest lower bound (meet) of parent and request. -/
def attenuate (parent requested : Capability) : Capability :=
  { maxTier           := Tier.meet parent.maxTier requested.maxTier
    allowTaintedWrite := parent.allowTaintedWrite && requested.allowTaintedWrite
    budgetLimit       := Nat.min parent.budgetLimit requested.budgetLimit }

/-- Capability partial order: `c₁ ⊑ c₂` means `c₁` has no more authority than `c₂`. -/
def Capability.le (c₁ c₂ : Capability) : Prop :=
  c₁.maxTier.rank ≤ c₂.maxTier.rank ∧
  (c₁.allowTaintedWrite = true → c₂.allowTaintedWrite = true) ∧
  c₁.budgetLimit ≤ c₂.budgetLimit

theorem Capability.le_refl (c : Capability) : c.le c :=
  ⟨Nat.le_refl _, fun h => h, Nat.le_refl _⟩

theorem Capability.le_trans {a b c : Capability} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1, fun h => hbc.2.1 (hab.2.1 h), Nat.le_trans hab.2.2 hbc.2.2⟩

/-- Theorem: `Capability.le` is antisymmetric, establishing a genuine partial order (poset). -/
theorem Capability.le_antisymm {a b : Capability} (hab : a.le b) (hba : b.le a) : a = b := by
  cases a with
  | mk t₁ w₁ b₁ =>
      cases b with
      | mk t₂ w₂ b₂ =>
          have ht : t₁ = t₂ := Tier.rank_injective (Nat.le_antisymm hab.1 hba.1)
          have hw : w₁ = w₂ := by
            cases w₁ <;> cases w₂
            · rfl
            · exact (Bool.noConfusion (hba.2.1 rfl))
            · exact (Bool.noConfusion (hab.2.1 rfl))
            · rfl
          have hb : b₁ = b₂ := Nat.le_antisymm hab.2.2 hba.2.2
          subst ht; subst hw; subst hb; rfl

/-- Theorem: Single delegation step can NEVER escalate tier, budget, or tainted-write authority. -/
theorem attenuate_le_parent (parent req : Capability) : (attenuate parent req).le parent := by
  refine ⟨Tier.meet_le_left _ _, ?_, Nat.min_le_left _ _⟩
  intro h
  simp [attenuate] at h
  exact h.1

/-- Theorem: Single delegation step is also bounded by the requested capability. -/
theorem attenuate_le_requested (parent req : Capability) : (attenuate parent req).le req := by
  refine ⟨Tier.meet_le_right _ _, ?_, Nat.min_le_right _ _⟩
  intro h
  simp [attenuate] at h
  exact h.2

/-- Theorem: Anti-Taint-Laundering — if parent forbids tainted writes, NO attenuation can re-enable them. -/
theorem attenuate_no_taint_laundering (parent req : Capability)
    (h : parent.allowTaintedWrite = false) :
    (attenuate parent req).allowTaintedWrite = false := by
  simp [attenuate, h]

/-- Theorem: `attenuate` is commutative (`a ⊓ b = b ⊓ a`). -/
theorem attenuate_comm (a b : Capability) : attenuate a b = attenuate b a := by
  cases a with
  | mk ta wa ba =>
      cases b with
      | mk tb wb bb =>
          simp only [attenuate, Tier.meet_comm, Bool.and_comm, Nat.min_comm]

/-- Theorem: `attenuate` is associative (`(a ⊓ b) ⊓ c = a ⊓ (b ⊓ c)`). -/
theorem attenuate_assoc (a b c : Capability) :
    attenuate (attenuate a b) c = attenuate a (attenuate b c) := by
  cases a with
  | mk ta wa ba =>
      cases b with
      | mk tb wb bb =>
          cases c with
          | mk tc wc bc =>
              simp only [attenuate, Tier.meet_assoc, Bool.and_assoc, Nat.min_assoc]

/-- Theorem: `attenuate` is idempotent (`a ⊓ a = a`). -/
theorem attenuate_idem (a : Capability) : attenuate a a = a := by
  cases a with
  | mk ta wa ba =>
      simp only [attenuate, Tier.meet_idem, Bool.and_self, Nat.min_self]

/-- Transitive multi-agent delegation across an arbitrary list of downstream hops. -/
def delegateChain (root : Capability) : List Capability → Capability
  | [] => root
  | req :: rest => delegateChain (attenuate root req) rest

/-- Theorem (Unbounded Induction over ∀ chain : List Capability):
    No multi-agent delegation chain of ANY length can ever escalate authority beyond `root`. -/
theorem delegateChain_monotone (root : Capability) (chain : List Capability) :
    (delegateChain root chain).le root := by
  induction chain generalizing root with
  | nil =>
      exact Capability.le_refl root
  | cons req rest ih =>
      simp only [delegateChain]
      exact Capability.le_trans (ih (attenuate root req)) (attenuate_le_parent root req)

end ProofGate
