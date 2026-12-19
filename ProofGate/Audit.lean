import ProofGate

/-!
# ProofGate.Audit — Kernel-Checked Axiom Footprint Verification

Running `lake env lean ProofGate/Audit.lean` causes Lean 4's trusted type-checking kernel
to emit the EXACT axiom dependencies of every flagship theorem.
CI enforces ZERO occurrences of `sorryAx` and ZERO custom axioms!
-/

#print axioms ProofGate.Taint.join_comm
#print axioms ProofGate.Taint.join_assoc
#print axioms ProofGate.attenuate_le_parent
#print axioms ProofGate.attenuate_no_taint_laundering
#print axioms ProofGate.delegateChain_monotone
#print axioms ProofGate.runTrace_preserves_safeState
#print axioms ProofGate.runTrace_budget_unbypassable
#print axioms ProofGate.runTrace_all_committed_safe
#print axioms ProofGate.noninterference_secret_payload
#print axioms ProofGate.hostile_tainted_injection_blocked
#print axioms ProofGate.airlock_erases_remarks
#print axioms ProofGate.airlock_rejects_control_bytes
#print axioms ProofGate.airlock_sound
#print axioms ProofGate.airlock_complete
#print axioms ProofGate.twoRoomStep_preserves_safeState
#print axioms ProofGate.merkle_leftmost_complete
#print axioms ProofGate.merkle_tamper_impossible
#print axioms ProofGate.auditChain_tamper_impossible
#print axioms ProofGate.optimize_sound
#print axioms ProofGate.compile_correct_general
#print axioms ProofGate.compileOpt_correct
#print axioms ProofGate.enterprisePolicy_vm_equiv_monitor
#print axioms ProofGate.runVmTrace_preserves_safeState
