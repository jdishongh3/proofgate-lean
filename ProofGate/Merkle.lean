/-!
# ProofGate.Merkle — Dolev-Yao Cryptographic Merkle Audit-Log Tamper-Impossibility

Mechanized symbolic cryptography proofs in Lean 4 over ANY collision-resistant compression
function `H : α → α → α` and injective leaf hash `leafH : β → α`:
1. `merkle_verify_complete`: Every genuine inclusion path verifies against the tree's root.
2. `merkle_tamper_impossible`: Under collision resistance, NO adversary can forge a valid
   inclusion proof for a modified leaf `v' ≠ v` against the same sibling path and root
   (proven by structural induction over arbitrary Merkle tree depth).
3. `auditChain_tamper_impossible`: Mutating ANY historical entry in a hash-chained audit log
   strictly changes the chain head digest.
-/

namespace ProofGate

/-- Collision-resistance predicate for a binary cryptographic hash combiner `H`. -/
def CollisionResistant {α : Type} (H : α → α → α) : Prop :=
  ∀ a₁ b₁ a₂ b₂, H a₁ b₁ = H a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Injectivity (second-preimage resistance) predicate for a domain-separated leaf hash. -/
def Injective {α β : Type} (f : β → α) : Prop :=
  ∀ x y, f x = f y → x = y

/-- RFC 9162 §2.1 domain separation between internal-node hashes (`0x01 || l || r`) and leaf hashes (`0x00 || v`).
    Prevents CVE-2012-2459 / second-preimage internal-node-as-leaf forgery attacks across different path depths. -/
def DomainSeparated {α β : Type} (H : α → α → α) (leafH : β → α) : Prop :=
  ∀ a b v, H a b ≠ leafH v

/-- Genesis anchor freshness: no internal hash-chain compression output equals the genesis sentinel. -/
def GenesisFresh {α : Type} (H : α → α → α) (genesis : α) : Prop :=
  ∀ a b, H a b ≠ genesis

/-- Binary Merkle tree storing audit records of type `β`. -/
inductive MerkleTree (β : Type) where
  | leaf (val : β)
  | node (left right : MerkleTree β)
  deriving DecidableEq, Repr

/-- Direction bit along a Merkle inclusion path. -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- Merkle authentication path: sequence of (sibling side, sibling hash) pairs from leaf to root. -/
abbrev MerklePath (α : Type) := List (Side × α)

/-- Compute the Merkle root digest of a tree under `(H, leafH)`. -/
def MerkleTree.root {α β : Type} (H : α → α → α) (leafH : β → α) : MerkleTree β → α
  | .leaf v     => leafH v
  | .node l r   => H (l.root H leafH) (r.root H leafH)

/-- Verify a leaf `v` and authentication path `p` against an expected `targetRoot`. -/
def verifyPath {α β : Type} [DecidableEq α]
    (H : α → α → α) (leafH : β → α) (targetRoot : α) (p : MerklePath α) (v : β) : Bool :=
  let computed := p.foldl (fun acc step =>
    match step with
    | (.left, sib)  => H sib acc
    | (.right, sib) => H acc sib) (leafH v)
  decide (computed = targetRoot)

/-- Pure hash-folding helper matching `verifyPath`. -/
def foldPath {α : Type} (H : α → α → α) (start : α) (p : MerklePath α) : α :=
  p.foldl (fun acc step =>
    match step with
    | (.left, sib)  => H sib acc
    | (.right, sib) => H acc sib) start

/-- Lemma: Under collision-resistant `H`, `foldPath H` is strictly injective in its starting leaf digest! -/
theorem foldPath_injective {α : Type} {H : α → α → α} (hCR : CollisionResistant H)
    (p : MerklePath α) : ∀ x y, foldPath H x p = foldPath H y p → x = y := by
  induction p with
  | nil =>
      intro x y h
      exact h
  | cons step rest ih =>
      intro x y h
      simp only [foldPath, List.foldl] at h
      have hstep := ih _ _ h
      cases step with
      | mk side sib =>
          cases side with
          | left  => exact (hCR sib x sib y hstep).2
          | right => exact (hCR x sib y sib hstep).1

/-- Extract the leftmost path of a Merkle tree (canonical membership witness). -/
def leftmostLeaf {β : Type} : MerkleTree β → β
  | .leaf v   => v
  | .node l _ => leftmostLeaf l

def leftmostPath {α β : Type} (H : α → α → α) (leafH : β → α) : MerkleTree β → MerklePath α
  | .leaf _   => []
  | .node l r => leftmostPath H leafH l ++ [(.right, r.root H leafH)]

/-- Linear $O(D)$ accumulator implementation of `leftmostPath` avoiding quadratic `++` appends. -/
def leftmostPathAcc {α β : Type} (H : α → α → α) (leafH : β → α) :
    MerkleTree β → MerklePath α → MerklePath α
  | .leaf _,   acc => acc
  | .node l r, acc => leftmostPathAcc H leafH l ((.right, r.root H leafH) :: acc)

def leftmostPathLinear {α β : Type} (H : α → α → α) (leafH : β → α) (t : MerkleTree β) :
    MerklePath α :=
  leftmostPathAcc H leafH t []

theorem leftmostPathAcc_eq {α β : Type} (H : α → α → α) (leafH : β → α)
    (t : MerkleTree β) (acc : MerklePath α) :
    leftmostPathAcc H leafH t acc = leftmostPath H leafH t ++ acc := by
  induction t generalizing acc with
  | leaf _ => rfl
  | node l r ihl _ =>
      simp only [leftmostPathAcc, leftmostPath, ihl, List.append_assoc, List.singleton_append]

theorem leftmostPathLinear_eq {α β : Type} (H : α → α → α) (leafH : β → α) (t : MerkleTree β) :
    leftmostPathLinear H leafH t = leftmostPath H leafH t := by
  unfold leftmostPathLinear
  rw [leftmostPathAcc_eq, List.append_nil]

@[csimp] theorem leftmostPath_eq_linear : @leftmostPath = @leftmostPathLinear := by
  funext α β H leafH t
  exact (leftmostPathLinear_eq H leafH t).symm

theorem foldPath_append {α : Type} (H : α → α → α) (start : α) (p₁ p₂ : MerklePath α) :
    foldPath H start (p₁ ++ p₂) = foldPath H (foldPath H start p₁) p₂ := by
  simp [foldPath, List.foldl_append]

/-- Theorem (Completeness): Every genuine extracted Merkle path verifies against the tree root. -/
theorem merkle_leftmost_complete {α β : Type} [DecidableEq α]
    (H : α → α → α) (leafH : β → α) (t : MerkleTree β) :
    verifyPath H leafH (t.root H leafH) (leftmostPath H leafH t) (leftmostLeaf t) = true := by
  unfold verifyPath
  change decide (foldPath H (leafH (leftmostLeaf t)) (leftmostPath H leafH t) = t.root H leafH) = true
  rw [decide_eq_true_eq]
  induction t with
  | leaf v => rfl
  | node l r ihl _ =>
      simp only [leftmostLeaf, leftmostPath, MerkleTree.root, foldPath_append]
      rw [ihl]
      rfl

/-- Theorem (DOLEV-YAO TAMPER-IMPOSSIBILITY):
    Under collision-resistant `H` and injective `leafH`, if a genuine leaf `v` verifies with path `p`
    against `root`, then NO forged leaf `v' ≠ v` can EVER verify with the same path `p` and `root`! -/
theorem merkle_tamper_impossible {α β : Type} [DecidableEq α]
    {H : α → α → α} {leafH : β → α}
    (hCR : CollisionResistant H) (hInj : Injective leafH)
    (root : α) (p : MerklePath α) (v v' : β)
    (hvalid : verifyPath H leafH root p v = true)
    (hne : v' ≠ v) :
    verifyPath H leafH root p v' = false := by
  unfold verifyPath at hvalid ⊢
  change decide (foldPath H (leafH v) p = root) = true at hvalid
  change decide (foldPath H (leafH v') p = root) = false
  rw [decide_eq_true_eq] at hvalid
  rw [decide_eq_false_iff_not]
  intro hforge
  have hEqFold : foldPath H (leafH v') p = foldPath H (leafH v) p := by
    rw [hforge, hvalid]
  have hEqLeaf : leafH v' = leafH v := foldPath_injective hCR p (leafH v') (leafH v) hEqFold
  exact hne (hInj v' v hEqLeaf)

/-- Hash-chained append-only audit log head computation. -/
def auditChainHead {α β : Type} (H : α → α → α) (leafH : β → α) (genesis : α) : List β → α
  | []        => genesis
  | e :: rest => H (auditChainHead H leafH genesis rest) (leafH e)

/-- Theorem (Append-Only Hash-Chain Tamper-Impossibility):
    Two equal-length audit logs with the exact same chain head MUST be element-for-element identical. -/
theorem auditChain_tamper_impossible {α β : Type}
    {H : α → α → α} {leafH : β → α}
    (hCR : CollisionResistant H) (hInj : Injective leafH)
    (genesis : α) (l₁ l₂ : List β) (hlen : l₁.length = l₂.length)
    (hhead : auditChainHead H leafH genesis l₁ = auditChainHead H leafH genesis l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => exact Nat.noConfusion hlen
  | cons x xs ih =>
      cases l₂ with
      | nil => exact Nat.noConfusion hlen
      | cons y ys =>
          simp only [auditChainHead] at hhead
          have ⟨hrest, hleaf⟩ := hCR _ _ _ _ hhead
          have hxy : x = y := hInj x y hleaf
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          have hxs : xs = ys := ih ys hlen' hrest
          rw [hxy, hxs]

/-- Structural membership predicate: `v` is an authentic leaf stored somewhere in `MerkleTree β`. -/
def MerkleTree.mem {β : Type} (v : β) : MerkleTree β → Prop
  | .leaf w   => v = w
  | .node l r => l.mem v ∨ r.mem v

/-- Executable authentication-path extractor for ANY leaf `v` in a Merkle tree. -/
def MerkleTree.findPath? {α β : Type} [DecidableEq β]
    (H : α → α → α) (leafH : β → α) (v : β) : MerkleTree β → Option (MerklePath α)
  | .leaf w => if v == w then some [] else none
  | .node l r =>
      match l.findPath? H leafH v with
      | some p => some (p ++ [(.right, r.root H leafH)])
      | none =>
          match r.findPath? H leafH v with
          | some p => some (p ++ [(.left, l.root H leafH)])
          | none => none

/-- Linear $O(D)$ difference-list path extractor: avoids both $O(D^2)$ list appends and wasted
    sibling `root` hashing on search misses. -/
def MerkleTree.findPathDL {α β : Type} [DecidableEq β]
    (H : α → α → α) (leafH : β → α) (v : β) : MerkleTree β → Option (MerklePath α → MerklePath α)
  | .leaf w => if v == w then some id else none
  | .node l r =>
      match l.findPathDL H leafH v with
      | some dl => some (fun tail => dl ((.right, r.root H leafH) :: tail))
      | none =>
          match r.findPathDL H leafH v with
          | some dl => some (fun tail => dl ((.left, l.root H leafH) :: tail))
          | none => none

/-- Linear $O(D)$ path-construction entrypoint proven equal to `MerkleTree.findPath?`. -/
def MerkleTree.findPathFast? {α β : Type} [DecidableEq β]
    (H : α → α → α) (leafH : β → α) (v : β) (t : MerkleTree β) : Option (MerklePath α) :=
  match t.findPathDL H leafH v with
  | none    => none
  | some dl => some (dl [])

private theorem findPathDL_spec {α β : Type} [DecidableEq β]
    (H : α → α → α) (leafH : β → α) (v : β) (t : MerkleTree β) :
    (t.findPathDL H leafH v = none ∧ t.findPath? H leafH v = none) ∨
    (∃ dl p, t.findPathDL H leafH v = some dl ∧ t.findPath? H leafH v = some p ∧
      ∀ tail, dl tail = p ++ tail) := by
  induction t with
  | leaf w =>
      unfold MerkleTree.findPathDL MerkleTree.findPath?
      cases h : (v == w)
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨id, [], by simp, by simp, fun _ => rfl⟩
  | node l r ihl ihr =>
      unfold MerkleTree.findPathDL MerkleTree.findPath?
      cases ihl with
      | inr hl =>
          rcases hl with ⟨dl, pl, hdl, hpl, heq⟩
          rw [hdl, hpl]
          refine Or.inr ⟨fun tail => dl ((.right, r.root H leafH) :: tail),
            pl ++ [(.right, r.root H leafH)], rfl, rfl, ?_⟩
          intro tail
          dsimp only
          rw [heq, List.append_assoc, List.singleton_append]
      | inl hl =>
          rw [hl.1, hl.2]
          cases ihr with
          | inl hr =>
              rw [hr.1, hr.2]
              exact Or.inl ⟨rfl, rfl⟩
          | inr hr =>
              rcases hr with ⟨dr, pr, hdr, hpr, heq⟩
              rw [hdr, hpr]
              refine Or.inr ⟨fun tail => dr ((.left, l.root H leafH) :: tail),
                pr ++ [(.left, l.root H leafH)], rfl, rfl, ?_⟩
              intro tail
              dsimp only
              rw [heq, List.append_assoc, List.singleton_append]

/-- Theorem: `MerkleTree.findPathFast?` is bit-for-bit identical to `MerkleTree.findPath?`. -/
theorem merkle_findPathFast_eq {α β : Type} [DecidableEq β]
    (H : α → α → α) (leafH : β → α) (v : β) (t : MerkleTree β) :
    t.findPathFast? H leafH v = t.findPath? H leafH v := by
  unfold MerkleTree.findPathFast?
  cases findPathDL_spec H leafH v t with
  | inl h => rw [h.1, h.2]
  | inr h =>
      rcases h with ⟨dl, p, hdl, hp, heq⟩
      rw [hdl, hp]
      dsimp only
      rw [heq, List.append_nil]

@[csimp] theorem findPath_eq_findPathFast : @MerkleTree.findPath? = @MerkleTree.findPathFast? := by
  funext α β inst H leafH v t
  exact (merkle_findPathFast_eq H leafH v t).symm

/-- Theorem (Merkle Tree Structural Uniqueness):
    Under collision-resistant `H`, injective `leafH`, and RFC 9162 domain separation,
    two trees with equal roots MUST be structurally identical (same topology and every leaf). -/
theorem merkle_root_injective {α β : Type}
    {H : α → α → α} {leafH : β → α}
    (hCR : CollisionResistant H) (hInj : Injective leafH) (hSep : DomainSeparated H leafH) :
    ∀ {t₁ t₂ : MerkleTree β}, t₁.root H leafH = t₂.root H leafH → t₁ = t₂
  | .leaf v₁, .leaf v₂, h => by
      simp only [MerkleTree.root] at h
      exact congrArg MerkleTree.leaf (hInj v₁ v₂ h)
  | .leaf v₁, .node l₂ r₂, h => by
      simp only [MerkleTree.root] at h
      exact False.elim (hSep (l₂.root H leafH) (r₂.root H leafH) v₁ h.symm)
  | .node l₁ r₁, .leaf v₂, h => by
      simp only [MerkleTree.root] at h
      exact False.elim (hSep (l₁.root H leafH) (r₁.root H leafH) v₂ h)
  | .node l₁ r₁, .node l₂ r₂, h => by
      simp only [MerkleTree.root] at h
      have ⟨hl, hr⟩ := hCR _ _ _ _ h
      have htl := merkle_root_injective hCR hInj hSep hl
      have htr := merkle_root_injective hCR hInj hSep hr
      rw [htl, htr]

/-- Helper: Any non-empty `foldPath` output is an image of `H` (cannot collide with a domain-separated leaf). -/
private theorem foldPath_nonempty_is_H {α : Type} (H : α → α → α)
    (start : α) (step : Side × α) (rest : MerklePath α) :
    ∃ x y, foldPath H start (step :: rest) = H x y := by
  induction rest generalizing start step with
  | nil =>
      cases step with
      | mk side sib =>
          cases side with
          | left  => exact ⟨sib, start, rfl⟩
          | right => exact ⟨start, sib, rfl⟩
  | cons next tail ih =>
      simp only [foldPath, List.foldl]
      exact ih _ next

/-- Internal soundness lemma: folding a leaf digest to a tree's root implies leaf membership,
    even when the adversary chooses BOTH the leaf `v` and an arbitrary path `p` of any depth! -/
private theorem foldPath_eq_root_implies_mem {α β : Type}
    {H : α → α → α} {leafH : β → α}
    (hCR : CollisionResistant H) (hInj : Injective leafH) (hSep : DomainSeparated H leafH)
    (t : MerkleTree β) (p : MerklePath α) (v : β)
    (h : foldPath H (leafH v) p = t.root H leafH) : t.mem v := by
  induction t generalizing p with
  | leaf w =>
      cases p with
      | nil =>
          simp only [foldPath, List.foldl, MerkleTree.root] at h
          exact hInj v w h
      | cons step rest =>
          have ⟨x, y, hxy⟩ := foldPath_nonempty_is_H H (leafH v) step rest
          simp only [MerkleTree.root] at h
          rw [hxy] at h
          exact False.elim (hSep x y w h)
  | node l r ihl ihr =>
      cases hrev : p.reverse with
      | nil =>
          have hp : p = [] := List.reverse_eq_nil_iff.mp hrev
          subst hp
          simp only [foldPath, List.foldl, MerkleTree.root] at h
          exact False.elim (hSep (l.root H leafH) (r.root H leafH) v h.symm)
      | cons last initRev =>
          have hp : p = initRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev
            simpa using this
          rw [hp, foldPath_append] at h
          simp only [MerkleTree.root] at h
          cases last with
          | mk side sib =>
              cases side with
              | left =>
                  simp only [foldPath, List.foldl] at h
                  have ⟨_, hr⟩ := hCR _ _ _ _ h
                  exact Or.inr (ihr initRev.reverse hr)
              | right =>
                  simp only [foldPath, List.foldl] at h
                  have ⟨hl, _⟩ := hCR _ _ _ _ h
                  exact Or.inl (ihl initRev.reverse hl)

/-- Theorem (ARBITRARY-PATH MERKLE SOUNDNESS / RFC 9162 SECOND-PREIMAGE IMPOSSIBILITY):
    Under collision-resistant `H`, injective `leafH`, and domain separation, NO adversary can
    forge ANY authentication path `p` (of any length or structure) to verify a non-member leaf `v`
    against `t.root H leafH`. Every verifying `(p, v)` pair proves `t.mem v`! -/
theorem merkle_verify_sound {α β : Type} [DecidableEq α]
    {H : α → α → α} {leafH : β → α}
    (hCR : CollisionResistant H) (hInj : Injective leafH) (hSep : DomainSeparated H leafH)
    (t : MerkleTree β) (p : MerklePath α) (v : β)
    (hvalid : verifyPath H leafH (t.root H leafH) p v = true) :
    t.mem v := by
  unfold verifyPath at hvalid
  change decide (foldPath H (leafH v) p = t.root H leafH) = true at hvalid
  rw [decide_eq_true_eq] at hvalid
  exact foldPath_eq_root_implies_mem hCR hInj hSep t p v hvalid

/-- Theorem (General Merkle Completeness):
    EVERY genuine leaf `v` anywhere in `t` (`t.mem v`) possesses a verifying inclusion path `p`. -/
theorem merkle_any_leaf_complete {α β : Type} [DecidableEq α]
    (H : α → α → α) (leafH : β → α) (t : MerkleTree β) (v : β) (hm : t.mem v) :
    ∃ p : MerklePath α, verifyPath H leafH (t.root H leafH) p v = true := by
  induction t with
  | leaf w =>
      simp only [MerkleTree.mem] at hm
      subst hm
      exact ⟨[], by simp [verifyPath, MerkleTree.root]⟩
  | node l r ihl ihr =>
      simp only [MerkleTree.mem] at hm
      cases hm with
      | inl hl =>
          have ⟨p, hp⟩ := ihl hl
          refine ⟨p ++ [(.right, r.root H leafH)], ?_⟩
          unfold verifyPath at hp ⊢
          change decide (foldPath H (leafH v) p = l.root H leafH) = true at hp
          change decide (foldPath H (leafH v) (p ++ [(.right, r.root H leafH)]) = H (l.root H leafH) (r.root H leafH)) = true
          rw [decide_eq_true_eq] at hp ⊢
          rw [foldPath_append, hp]
          rfl
      | inr hr =>
          have ⟨p, hp⟩ := ihr hr
          refine ⟨p ++ [(.left, l.root H leafH)], ?_⟩
          unfold verifyPath at hp ⊢
          change decide (foldPath H (leafH v) p = r.root H leafH) = true at hp
          change decide (foldPath H (leafH v) (p ++ [(.left, l.root H leafH)]) = H (l.root H leafH) (r.root H leafH)) = true
          rw [decide_eq_true_eq] at hp ⊢
          rw [foldPath_append, hp]
          rfl

/-- Theorem (Verified Path Extractor Soundness):
    Every path emitted by `MerkleTree.findPath?` verifies against the tree root. -/
theorem merkle_findPath_sound {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : α → α → α) (leafH : β → α) (t : MerkleTree β) (v : β) (p : MerklePath α)
    (h : t.findPath? H leafH v = some p) :
    verifyPath H leafH (t.root H leafH) p v = true := by
  induction t generalizing p with
  | leaf w =>
      unfold MerkleTree.findPath? at h
      by_cases heq : (v == w) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        have hvw : v = w := eq_of_beq heq
        subst hvw; subst h
        simp [verifyPath, MerkleTree.root]
      · simp [heq] at h
  | node l r ihl ihr =>
      unfold MerkleTree.findPath? at h
      cases hl : l.findPath? H leafH v with
      | some pl =>
          simp only [hl, Option.some.injEq] at h
          subst h
          have hp := ihl pl hl
          unfold verifyPath at hp ⊢
          change decide (foldPath H (leafH v) pl = l.root H leafH) = true at hp
          change decide (foldPath H (leafH v) (pl ++ [(.right, r.root H leafH)]) = H (l.root H leafH) (r.root H leafH)) = true
          rw [decide_eq_true_eq] at hp ⊢
          rw [foldPath_append, hp]
          rfl
      | none =>
          simp only [hl] at h
          cases hr : r.findPath? H leafH v with
          | some pr =>
              simp only [hr, Option.some.injEq] at h
              subst h
              have hp := ihr pr hr
              unfold verifyPath at hp ⊢
              change decide (foldPath H (leafH v) pr = r.root H leafH) = true at hp
              change decide (foldPath H (leafH v) (pr ++ [(.left, l.root H leafH)]) = H (l.root H leafH) (r.root H leafH)) = true
              rw [decide_eq_true_eq] at hp ⊢
              rw [foldPath_append, hp]
              rfl
          | none =>
              simp [hr] at h

/-- Theorem (Unbounded-Length Append-Only Hash-Chain Tamper-Impossibility):
    With a domain-separated genesis sentinel (`GenesisFresh H genesis`), two audit logs of ANY
    lengths (no equal-length precondition!) with equal head digests MUST be identical. -/
theorem auditChain_unbounded_tamper_impossible {α β : Type}
    {H : α → α → α} {leafH : β → α} {genesis : α}
    (hCR : CollisionResistant H) (hInj : Injective leafH) (hGen : GenesisFresh H genesis) :
    ∀ (l₁ l₂ : List β),
      auditChainHead H leafH genesis l₁ = auditChainHead H leafH genesis l₂ → l₁ = l₂
  | [], [], _ => rfl
  | [], y :: ys, h => by
      simp only [auditChainHead] at h
      exact False.elim (hGen _ _ h.symm)
  | x :: xs, [], h => by
      simp only [auditChainHead] at h
      exact False.elim (hGen _ _ h)
  | x :: xs, y :: ys, h => by
      simp only [auditChainHead] at h
      have ⟨hrest, hleaf⟩ := hCR _ _ _ _ h
      have hxy : x = y := hInj x y hleaf
      have hxs : xs = ys := auditChain_unbounded_tamper_impossible hCR hInj hGen xs ys hrest
      rw [hxy, hxs]

end ProofGate
