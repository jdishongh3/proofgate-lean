import ProofGate

/-!
# ProofGate.Audit — Exhaustive Kernel-Checked Axiom Footprint Verification

Running `lake env lean ProofGate/Audit.lean` causes Lean 4's trusted type-checking kernel
to emit the EXACT axiom dependencies of EVERY public theorem across all 5 modules.
CI enforces an allowlist of strictly `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`,
zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero custom axioms) and verifies 100% coverage
of every public theorem in `ProofGate/`.
-/

-- Lattice.lean (29 public theorems)
#print axioms ProofGate.Taint.join_comm
#print axioms ProofGate.Taint.join_assoc
#print axioms ProofGate.Taint.join_idem
#print axioms ProofGate.Taint.join_tainted_left
#print axioms ProofGate.Taint.join_tainted_right
#print axioms ProofGate.Taint.le_join_left
#print axioms ProofGate.Taint.le_join_right
#print axioms ProofGate.Taint.join_clean_iff
#print axioms ProofGate.Tier.rank_injective
#print axioms ProofGate.Tier.rank_le_three
#print axioms ProofGate.Tier.meet_le_left
#print axioms ProofGate.Tier.meet_le_right
#print axioms ProofGate.Tier.meet_comm
#print axioms ProofGate.Tier.meet_assoc
#print axioms ProofGate.Tier.meet_idem
#print axioms ProofGate.Tier.fromNat?_rank
#print axioms ProofGate.Tier.le_refl
#print axioms ProofGate.Tier.le_trans
#print axioms ProofGate.Tier.ge_t0Read
#print axioms ProofGate.Capability.le_refl
#print axioms ProofGate.Capability.le_trans
#print axioms ProofGate.Capability.le_antisymm
#print axioms ProofGate.attenuate_le_parent
#print axioms ProofGate.attenuate_le_requested
#print axioms ProofGate.attenuate_no_taint_laundering
#print axioms ProofGate.attenuate_comm
#print axioms ProofGate.attenuate_assoc
#print axioms ProofGate.attenuate_idem
#print axioms ProofGate.delegateChain_monotone

-- StateMachine.lean (22 public theorems)
#print axioms ProofGate.safeState_initial
#print axioms ProofGate.compliant_budget
#print axioms ProofGate.compliant_tier3
#print axioms ProofGate.compliant_taint_escalation
#print axioms ProofGate.compliant_implies_actionSafe
#print axioms ProofGate.step_preserves_safeState
#print axioms ProofGate.runTrace_preserves_safeState
#print axioms ProofGate.runTrace_budgetCap_const
#print axioms ProofGate.runTrace_budget_unbypassable
#print axioms ProofGate.runTrace_all_committed_safe
#print axioms ProofGate.lowEquiv_isCompliant
#print axioms ProofGate.step_noninterference
#print axioms ProofGate.noninterference_secret_payload
#print axioms ProofGate.hostile_tainted_injection_blocked
#print axioms ProofGate.step_taint_monotone
#print axioms ProofGate.runTrace_taint_monotone
#print axioms ProofGate.sticky_taint_injection_blocked
#print axioms ProofGate.runTrace_publicLedger_exact
#print axioms ProofGate.runTrace_event_conservation
#print axioms ProofGate.noninterference_committedLog
#print axioms ProofGate.capPermits_monotone
#print axioms ProofGate.delegateChain_never_expands_authority

-- Airlock.lean (17 public theorems)
#print axioms ProofGate.airlock_erases_remarks
#print axioms ProofGate.airlock_rejects_control_bytes
#print axioms ProofGate.airlock_sound
#print axioms ProofGate.airlock_complete
#print axioms ProofGate.twoRoomStep_preserves_safeState
#print axioms ProofGate.runTwoRoomTrace_budgetCap_const
#print axioms ProofGate.runTwoRoomTrace_preserves_safeState
#print axioms ProofGate.runTwoRoomTrace_budget_unbypassable
#print axioms ProofGate.isControlOrCovertChar_unicode_tag
#print axioms ProofGate.isControlOrCovertChar_bidi_override
#print axioms ProofGate.isControlOrCovertChar_variation_selector
#print axioms ProofGate.isControlOrCovertChar_printable_ascii_false
#print axioms ProofGate.ingestRawInput_rejects_covert
#print axioms ProofGate.runTwoRoomTrace_taint_monotone
#print axioms ProofGate.runTwoRoomTrace_event_conservation
#print axioms ProofGate.twoRoomStep_noninterference
#print axioms ProofGate.twoRoom_noninterference

-- Merkle.lean (15 public theorems)
#print axioms ProofGate.foldPath_injective
#print axioms ProofGate.leftmostPathAcc_eq
#print axioms ProofGate.leftmostPathLinear_eq
#print axioms ProofGate.leftmostPath_eq_linear
#print axioms ProofGate.foldPath_append
#print axioms ProofGate.merkle_leftmost_complete
#print axioms ProofGate.merkle_tamper_impossible
#print axioms ProofGate.auditChain_tamper_impossible
#print axioms ProofGate.merkle_findPathFast_eq
#print axioms ProofGate.findPath_eq_findPathFast
#print axioms ProofGate.merkle_root_injective
#print axioms ProofGate.merkle_verify_sound
#print axioms ProofGate.merkle_any_leaf_complete
#print axioms ProofGate.merkle_findPath_sound
#print axioms ProofGate.auditChain_unbounded_tamper_impossible

-- PolicyCompiler.lean (23 public theorems)
#print axioms ProofGate.optimize_sound
#print axioms ProofGate.execVM_append
#print axioms ProofGate.compile_correct_general
#print axioms ProofGate.compileOpt_correct
#print axioms ProofGate.runCompiledPolicy_eq_eval
#print axioms ProofGate.enterprisePolicy_vm_equiv_monitor
#print axioms ProofGate.vmStep_eq_step
#print axioms ProofGate.runVmTrace_preserves_safeState
#print axioms ProofGate.compileAcc_eq_append
#print axioms ProofGate.compileLinear_eq_compile
#print axioms ProofGate.compile_eq_compileLinear
#print axioms ProofGate.checkStackDepth_append
#print axioms ProofGate.checkStackDepth_sound
#print axioms ProofGate.verifyBytecode_sound
#print axioms ProofGate.compile_checkStackDepth
#print axioms ProofGate.compileOpt_verifyBytecode
#print axioms ProofGate.twoRoomVmStep_eq_twoRoomStep
#print axioms ProofGate.runTwoRoomVmTrace_preserves_safeState
#print axioms ProofGate.runTwoRoomVmTrace_budget_unbypassable
#print axioms ProofGate.runTwoRoomVmTrace_eq_runTwoRoomTrace
#print axioms ProofGate.runTwoRoomVmTrace_taint_monotone
#print axioms ProofGate.runTwoRoomVmTrace_event_conservation
#print axioms ProofGate.twoRoomVm_noninterference
