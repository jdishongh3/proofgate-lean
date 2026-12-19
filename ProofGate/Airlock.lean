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
  | n + 4 => omega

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

end ProofGate
