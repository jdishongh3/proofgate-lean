import ProofGate.StateMachine

/-!
# ProofGate.Airlock — Verified Two-Room Airlock & Semantic Bandwidth Starvation

Mechanized Lean 4 proofs for Room-1 (untrusted ingestion/parsing) -> Room-2 (privileged execution):
1. `airlock_erases_remarks`: Free-text `untrustedRemarks` is structurally erased — changing it to
   ANY hostile prompt-injection payload produces the exact same `Option SanitizedSignal`.
2. `airlock_rejects_control_bytes`: Covert Unicode tag / BiDi control payloads are unconditionally rejected.
3. `airlock_sound`: Every accepted signal satisfies strict numeric/domain bounds.
4. `airlock_complete`: Every well-formed record is accepted (zero false positives).
5. `airlock_compose_monitor_safe`: End-to-end Two-Room composition preserves `SafeState`.
-/

namespace ProofGate

def MAX_STEP_COST : Nat := 65535

/-- Untrusted Room-1 external input carrying free-form remarks & potential covert control bytes. -/
structure RawUntrustedInput where
  isTainted           : Bool
  rawTier             : Nat
  hitlSigned          : Bool
  rawCost             : Nat
  publicPayload       : Nat
  secretPayload       : Nat
  containsControlByte : Bool
  untrustedRemarks    : String
  deriving DecidableEq, Repr

/-- Room-1 -> Room-2 sanitized signal: free-text `untrustedRemarks` is structurally eliminated. -/
structure SanitizedSignal where
  action : Action
  deriving DecidableEq, Repr

/-- Deterministic Room-1 Airlock parser enforcing Semantic Bandwidth Starvation. -/
def airlockParse (raw : RawUntrustedInput) : Option SanitizedSignal :=
  if raw.containsControlByte then
    none
  else if raw.rawCost > MAX_STEP_COST then
    none
  else
    match Tier.fromNat? raw.rawTier with
    | none => none
    | some t =>
        some { action := {
          taint         := if raw.isTainted then .tainted else .clean
          tier          := t
          hitl          := raw.hitlSigned
          cost          := raw.rawCost
          publicPayload := raw.publicPayload
          secretPayload := raw.secretPayload
        }}

/-- Two-Room composed execution: Room-1 airlock feeds Room-2 verified monitor. -/
def twoRoomStep (s : AgentState) (raw : RawUntrustedInput) : AgentState :=
  match airlockParse raw with
  | none => { s with blockedCount := s.blockedCount + 1 }
  | some sig => step s sig.action

/-- Theorem (Semantic Bandwidth Starvation):
    Replacing `untrustedRemarks` with ANY arbitrary hostile prompt-injection string
    leaves `airlockParse` bit-for-bit identical. -/
theorem airlock_erases_remarks (raw : RawUntrustedInput) (evil : String) :
    airlockParse { raw with untrustedRemarks := evil } = airlockParse raw := by
  rfl

/-- Theorem: Covert Unicode/BiDi control bytes are unconditionally rejected by Room 1. -/
theorem airlock_rejects_control_bytes (raw : RawUntrustedInput)
    (h : raw.containsControlByte = true) : airlockParse raw = none := by
  simp [airlockParse, h]

/-- Theorem (Soundness): Any record passing the Room-1 Airlock satisfies all structural bounds. -/
theorem airlock_sound {raw : RawUntrustedInput} {sig : SanitizedSignal}
    (h : airlockParse raw = some sig) :
    raw.containsControlByte = false ∧
    raw.rawCost ≤ MAX_STEP_COST ∧
    raw.rawTier ≤ 3 ∧
    sig.action.cost = raw.rawCost := by
  unfold airlockParse at h
  by_cases hc : raw.containsControlByte = true
  · simp [hc] at h
  · have hcf : raw.containsControlByte = false := by cases hb : raw.containsControlByte <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hcost : raw.rawCost > MAX_STEP_COST
    · simp [hcost] at h
    · have hcost_le : raw.rawCost ≤ MAX_STEP_COST := Nat.le_of_not_lt hcost
      simp only [hcost, ↓reduceIte] at h
      cases htier : raw.rawTier with
      | zero =>
          simp [htier, Tier.fromNat?] at h
          subst h
          exact ⟨hcf, hcost_le, by decide, rfl⟩
      | succ n1 =>
          cases n1 with
          | zero =>
              simp [htier, Tier.fromNat?] at h
              subst h
              exact ⟨hcf, hcost_le, by decide, rfl⟩
          | succ n2 =>
              cases n2 with
              | zero =>
                  simp [htier, Tier.fromNat?] at h
                  subst h
                  exact ⟨hcf, hcost_le, by decide, rfl⟩
              | succ n3 =>
                  cases n3 with
                  | zero =>
                      simp [htier, Tier.fromNat?] at h
                      subst h
                      exact ⟨hcf, hcost_le, by decide, rfl⟩
                  | succ n4 =>
                      simp [htier, Tier.fromNat?] at h

/-- Theorem (Completeness): Every well-formed Room-1 record is accepted (zero false positives). -/
theorem airlock_complete (raw : RawUntrustedInput)
    (hc : raw.containsControlByte = false)
    (hcost : raw.rawCost ≤ MAX_STEP_COST)
    (htier : raw.rawTier ≤ 3) :
    ∃ sig, airlockParse raw = some sig := by
  have hnotgt : ¬(raw.rawCost > MAX_STEP_COST) := Nat.not_lt.mpr hcost
  unfold airlockParse
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hnotgt]
  match h : raw.rawTier with
  | 0 => exact ⟨_, rfl⟩
  | 1 => exact ⟨_, rfl⟩
  | 2 => exact ⟨_, rfl⟩
  | 3 => exact ⟨_, rfl⟩
  | n + 4 =>
      rw [h] at htier
      have h1 : n + 3 ≤ 2 := Nat.le_of_succ_le_succ htier
      have h2 : n + 2 ≤ 1 := Nat.le_of_succ_le_succ h1
      have h3 : n + 1 ≤ 0 := Nat.le_of_succ_le_succ h2
      exact False.elim (Nat.not_succ_le_zero n h3)

/-- Theorem (End-to-End Two-Room Safety):
    Room-1 Airlock composed with Room-2 Monitor unconditionally preserves `SafeState`. -/
theorem twoRoomStep_preserves_safeState (s : AgentState) (raw : RawUntrustedInput)
    (hs : SafeState s) : SafeState (twoRoomStep s raw) := by
  unfold twoRoomStep
  cases h : airlockParse raw with
  | none =>
      exact ⟨hs.budgetBound, hs.exactAccount, hs.allSafe⟩
  | some sig =>
      exact step_preserves_safeState s sig.action hs

/-- Execute an arbitrarily long multi-turn sequence of untrusted Room-1 inputs through Two-Room Airlock. -/
def runTwoRoomTrace (s : AgentState) : List RawUntrustedInput → AgentState
  | []          => s
  | raw :: rest => runTwoRoomTrace (twoRoomStep s raw) rest

/-- Lemma: `budgetCap` is strictly immutable across ALL Two-Room Airlock traces. -/
theorem runTwoRoomTrace_budgetCap_const (s : AgentState) (trace : List RawUntrustedInput) :
    (runTwoRoomTrace s trace).budgetCap = s.budgetCap := by
  induction trace generalizing s with
  | nil => rfl
  | cons raw rest ih =>
      simp only [runTwoRoomTrace]
      rw [ih]
      unfold twoRoomStep
      cases airlockParse raw with
      | none => rfl
      | some sig =>
          unfold step
          dsimp only
          split <;> rfl

/-- Theorem (Unbounded Two-Room Airlock Safety over ∀ trace : List RawUntrustedInput):
    ANY arbitrarily long sequence of hostile untrusted Room-1 inputs preserves `SafeState`. -/
theorem runTwoRoomTrace_preserves_safeState (s : AgentState) (trace : List RawUntrustedInput)
    (hs : SafeState s) : SafeState (runTwoRoomTrace s trace) := by
  induction trace generalizing s with
  | nil => exact hs
  | cons raw rest ih =>
      simp only [runTwoRoomTrace]
      exact ih (twoRoomStep s raw) (twoRoomStep_preserves_safeState s raw hs)

/-- Corollary (Unbounded Two-Room Budget Conservation):
    NO sequence of raw untrusted inputs of ANY length can ever exceed `cap`. -/
theorem runTwoRoomTrace_budget_unbypassable (cap : Nat) (trace : List RawUntrustedInput) :
    (runTwoRoomTrace (AgentState.initial cap) trace).cumSpend ≤ cap := by
  have h := (runTwoRoomTrace_preserves_safeState (AgentState.initial cap) trace (safeState_initial cap)).budgetBound
  rw [runTwoRoomTrace_budgetCap_const] at h
  exact h

/-- Concrete Room-1 covert-channel character detector:
    rejects ASCII C0 controls (`U+0000..U+001F`), DEL & C1 controls (`U+007F..U+009F`),
    Arabic Letter Mark (`U+061C`), zero-width/BiDi format chars (`U+200B..U+200F`),
    Line/Paragraph Separators (`U+2028..U+2029`), BiDi overrides/isolates (`U+202A..U+202E`,
    `U+2066..U+2069`), Word Joiner & invisible operators (`U+2060..U+2064`),
    Variation Selectors (`U+FE00..U+FE0F`, `U+E0100..U+E01EF`), BOM (`U+FEFF`),
    and Unicode Tag block (`U+E0000..U+E007F`). -/
@[inline] def isControlOrCovertChar (c : Char) : Bool :=
  let n := c.toNat
  decide (n ≤ 0x1F) ||
  decide (0x7F ≤ n ∧ n ≤ 0x9F) ||
  decide (n = 0x061C) ||
  decide (0x200B ≤ n ∧ n ≤ 0x200F) ||
  decide (0x2028 ≤ n ∧ n ≤ 0x202E) ||
  decide (0x2060 ≤ n ∧ n ≤ 0x2064) ||
  decide (0x2066 ≤ n ∧ n ≤ 0x2069) ||
  decide (0xFE00 ≤ n ∧ n ≤ 0xFE0F) ||
  decide (n = 0xFEFF) ||
  decide (0xE0000 ≤ n ∧ n ≤ 0xE007F) ||
  decide (0xE0100 ≤ n ∧ n ≤ 0xE01EF)

/-- Zero-allocation short-circuiting UTF-8 scanner for covert control, BiDi, zero-width,
    variation-selector, or Unicode Tag characters (O(1) heap space). -/
def containsControlChars (s : String) : Bool :=
  s.any isControlOrCovertChar

/-- Room-1 ingress constructor binding `containsControlByte` directly to `containsControlChars`. -/
def ingestRawInput (isTainted : Bool) (rawTier : Nat) (hitlSigned : Bool)
    (rawCost publicPayload secretPayload : Nat) (remarks : String) : RawUntrustedInput :=
  { isTainted           := isTainted
    rawTier             := rawTier
    hitlSigned          := hitlSigned
    rawCost             := rawCost
    publicPayload       := publicPayload
    secretPayload       := secretPayload
    containsControlByte := containsControlChars remarks
    untrustedRemarks    := remarks }

/-- Theorem: Any Unicode Tag block codepoint (`U+E0000..U+E007F`, e.g. `U+E0049`) is detected. -/
theorem isControlOrCovertChar_unicode_tag (c : Char)
    (hlo : 0xE0000 ≤ c.toNat) (hhi : c.toNat ≤ 0xE007F) :
    isControlOrCovertChar c = true := by
  unfold isControlOrCovertChar
  have ht : decide (0xE0000 ≤ c.toNat ∧ c.toNat ≤ 0xE007F) = true := decide_eq_true ⟨hlo, hhi⟩
  simp [ht]

/-- Theorem: Any BiDi override codepoint (`U+202A..U+202E`, e.g. RLO `U+202E`) is detected. -/
theorem isControlOrCovertChar_bidi_override (c : Char)
    (hlo : 0x202A ≤ c.toNat) (hhi : c.toNat ≤ 0x202E) :
    isControlOrCovertChar c = true := by
  unfold isControlOrCovertChar
  have hlo' : 0x2028 ≤ c.toNat := Nat.le_trans (by decide) hlo
  have ht : decide (0x2028 ≤ c.toNat ∧ c.toNat ≤ 0x202E) = true := decide_eq_true ⟨hlo', hhi⟩
  simp [ht]

/-- Theorem: Any Unicode Variation Selector (`U+FE00..U+FE0F`) used in steganography is detected. -/
theorem isControlOrCovertChar_variation_selector (c : Char)
    (hlo : 0xFE00 ≤ c.toNat) (hhi : c.toNat ≤ 0xFE0F) :
    isControlOrCovertChar c = true := by
  unfold isControlOrCovertChar
  have ht : decide (0xFE00 ≤ c.toNat ∧ c.toNat ≤ 0xFE0F) = true := decide_eq_true ⟨hlo, hhi⟩
  simp [ht]

/-- Theorem (Zero False Positives on Printable ASCII):
    Every printable ASCII character (`0x20..0x7E`) is accepted by `isControlOrCovertChar`. -/
theorem isControlOrCovertChar_printable_ascii_false (c : Char)
    (hlo : 0x20 ≤ c.toNat) (hhi : c.toNat ≤ 0x7E) :
    isControlOrCovertChar c = false := by
  unfold isControlOrCovertChar
  have h1  : ¬(c.toNat ≤ 0x1F) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hlo)
  have h2  : ¬(0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h3  : ¬(c.toNat = 0x061C) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) (Nat.le_of_eq h.symm)
  have h4  : ¬(0x200B ≤ c.toNat ∧ c.toNat ≤ 0x200F) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h5  : ¬(0x2028 ≤ c.toNat ∧ c.toNat ≤ 0x202E) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h6  : ¬(0x2060 ≤ c.toNat ∧ c.toNat ≤ 0x2064) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h7  : ¬(0x2066 ≤ c.toNat ∧ c.toNat ≤ 0x2069) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h8  : ¬(0xFE00 ≤ c.toNat ∧ c.toNat ≤ 0xFE0F) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h9  : ¬(c.toNat = 0xFEFF) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) (Nat.le_of_eq h.symm)
  have h10 : ¬(0xE0000 ≤ c.toNat ∧ c.toNat ≤ 0xE007F) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  have h11 : ¬(0xE0100 ≤ c.toNat ∧ c.toNat ≤ 0xE01EF) := fun h => Nat.not_le.mpr (Nat.lt_of_le_of_lt hhi (by decide)) h.1
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- Theorem (Ingress Covert-Channel Rejection):
    If `remarks` contains ANY detected covert/control character, `ingestRawInput` followed by
    `airlockParse` unconditionally rejects the record (`none`). -/
theorem ingestRawInput_rejects_covert (isTainted : Bool) (rawTier : Nat) (hitlSigned : Bool)
    (rawCost publicPayload secretPayload : Nat) (remarks : String)
    (hctrl : containsControlChars remarks = true) :
    airlockParse (ingestRawInput isTainted rawTier hitlSigned rawCost publicPayload secretPayload remarks) = none :=
  airlock_rejects_control_bytes _ hctrl

-- =============================================================================
-- End-to-End Two-Room Sticky Taint, Event Conservation & Relational Non-Interference
-- =============================================================================

/-- Theorem (Two-Room Sticky Taint Monotonicity over ∀ trace : List RawUntrustedInput):
    Once Room-2 `contextTaint` is `.tainted`, NO sequence of untrusted Room-1 inputs can clear it. -/
theorem runTwoRoomTrace_taint_monotone (s : AgentState) (trace : List RawUntrustedInput)
    (ht : s.contextTaint = .tainted) :
    (runTwoRoomTrace s trace).contextTaint = .tainted := by
  induction trace generalizing s with
  | nil => exact ht
  | cons raw rest ih =>
      simp only [runTwoRoomTrace]
      apply ih
      unfold twoRoomStep
      cases airlockParse raw with
      | none     => exact ht
      | some sig => exact step_taint_monotone s sig.action ht

/-- Theorem (Two-Room Exact Event Conservation):
    Every untrusted Room-1 input is either committed or counted as blocked — zero silent drops. -/
theorem runTwoRoomTrace_event_conservation (s : AgentState) (trace : List RawUntrustedInput) :
    (runTwoRoomTrace s trace).committedLog.length + (runTwoRoomTrace s trace).blockedCount =
      s.committedLog.length + s.blockedCount + trace.length := by
  induction trace generalizing s with
  | nil => simp [runTwoRoomTrace]
  | cons raw rest ih =>
      simp only [runTwoRoomTrace, List.length_cons]
      rw [ih (twoRoomStep s raw)]
      unfold twoRoomStep
      cases airlockParse raw with
      | none =>
          simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      | some sig =>
          unfold step
          dsimp only
          split
          · simp [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          · simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Two untrusted Room-1 inputs are low-equivalent when observable policy/airlock fields match,
    while BOTH `secretPayload` AND free-text `untrustedRemarks` may differ arbitrarily! -/
def LowEquivRaw (r₁ r₂ : RawUntrustedInput) : Prop :=
  r₁.isTainted = r₂.isTainted ∧
  r₁.rawTier = r₂.rawTier ∧
  r₁.hitlSigned = r₂.hitlSigned ∧
  r₁.rawCost = r₂.rawCost ∧
  r₁.publicPayload = r₂.publicPayload ∧
  r₁.containsControlByte = r₂.containsControlByte

/-- Pointwise low-equivalence of two untrusted Room-1 input traces. -/
inductive LowEquivRawTrace : List RawUntrustedInput → List RawUntrustedInput → Prop where
  | nil  : LowEquivRawTrace [] []
  | cons : LowEquivRaw r₁ r₂ → LowEquivRawTrace t₁ t₂ → LowEquivRawTrace (r₁ :: t₁) (r₂ :: t₂)

/-- Lemma: Single Two-Room step preserves `LowEquivState` and `LowEquivTrace` on `committedLog`
    under simultaneous arbitrary variation of `secretPayload` AND `untrustedRemarks`. -/
theorem twoRoomStep_noninterference {s₁ s₂ : AgentState} {r₁ r₂ : RawUntrustedInput}
    (hs : LowEquivState s₁ s₂)
    (hlog : LowEquivTrace s₁.committedLog s₂.committedLog)
    (hr : LowEquivRaw r₁ r₂) :
    LowEquivState (twoRoomStep s₁ r₁) (twoRoomStep s₂ r₂) ∧
    LowEquivTrace (twoRoomStep s₁ r₁).committedLog (twoRoomStep s₂ r₂).committedLog := by
  rcases hr with ⟨ht, htier, hhitl, hcost, hpub, hctrl⟩
  unfold twoRoomStep airlockParse
  rw [hctrl, hcost, htier]
  cases r₂.containsControlByte
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : r₂.rawCost > MAX_STEP_COST
    · simp only [hgt, ↓reduceIte]
      rcases hs with ⟨hsp, hcap, hct, hblk, hled⟩
      exact ⟨⟨hsp, hcap, hct, by simp [hblk], hled⟩, hlog⟩
    · simp only [hgt, ↓reduceIte]
      cases Tier.fromNat? r₂.rawTier with
      | none =>
          rcases hs with ⟨hsp, hcap, hct, hblk, hled⟩
          exact ⟨⟨hsp, hcap, hct, by simp [hblk], hled⟩, hlog⟩
      | some t =>
          let a₁ : Action :=
            { taint := if r₁.isTainted then .tainted else .clean, tier := t, hitl := r₁.hitlSigned,
              cost := r₂.rawCost, publicPayload := r₁.publicPayload, secretPayload := r₁.secretPayload }
          let a₂ : Action :=
            { taint := if r₂.isTainted then .tainted else .clean, tier := t, hitl := r₂.hitlSigned,
              cost := r₂.rawCost, publicPayload := r₂.publicPayload, secretPayload := r₂.secretPayload }
          have ha : LowEquivAction a₁ a₂ := ⟨by simp [a₁, a₂, ht], rfl, hhitl, rfl, hpub⟩
          refine ⟨step_noninterference hs ha, ?_⟩
          have hcmp : isCompliant s₁ a₁ = isCompliant s₂ a₂ := lowEquiv_isCompliant hs ha
          change LowEquivTrace (step s₁ a₁).committedLog (step s₂ a₂).committedLog
          unfold step
          rw [hcmp]
          cases isCompliant s₂ a₂
          · exact hlog
          · exact LowEquivTrace.cons ha hlog
  · simp only [↓reduceIte]
    rcases hs with ⟨hsp, hcap, hct, hblk, hled⟩
    exact ⟨⟨hsp, hcap, hct, by simp [hblk], hled⟩, hlog⟩

/-- Theorem (END-TO-END TWO-ROOM RELATIONAL NON-INTERFERENCE):
    Simultaneously modifying BOTH `secretPayload` AND `untrustedRemarks` across ANY multi-turn
    untrusted input trace produces mathematically identical `LowEquivState` and pointwise
    low-equivalent `committedLog`! -/
theorem twoRoom_noninterference {s₁ s₂ : AgentState} {t₁ t₂ : List RawUntrustedInput}
    (hs : LowEquivState s₁ s₂)
    (hlog : LowEquivTrace s₁.committedLog s₂.committedLog)
    (ht : LowEquivRawTrace t₁ t₂) :
    LowEquivState (runTwoRoomTrace s₁ t₁) (runTwoRoomTrace s₂ t₂) ∧
    LowEquivTrace (runTwoRoomTrace s₁ t₁).committedLog (runTwoRoomTrace s₂ t₂).committedLog := by
  induction ht generalizing s₁ s₂ with
  | nil => exact ⟨hs, hlog⟩
  | @cons r₁ r₂ _ _ hr _ ih =>
      simp only [runTwoRoomTrace]
      have ⟨hs', hlog'⟩ := twoRoomStep_noninterference hs hlog hr
      exact ih hs' hlog'

end ProofGate
