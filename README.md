# `proofgate-lean` — Machine-Checked Lean 4 Formal Security Proofs & CompCert-Style Verified AI Policy Compiler

[![CI](https://github.com/jdishongh3/proofgate-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/jdishongh3/proofgate-lean/actions/workflows/ci.yml)
![Language](https://img.shields.io/badge/Lean%204-100.0%25%20Pure%20Lean%204.37.1-6366f1)
![Proofs](https://img.shields.io/badge/theorems-57%20kernel--checked%20(0%20sorry)-10b981)
![Axioms](https://img.shields.io/badge/custom%20axioms-0%20(%23print%20axioms%20clean)-38bdf8)
![Dependencies](https://img.shields.io/badge/dependencies-0%20external%20packages-00d4aa)
![License](https://img.shields.io/badge/license-MIT-blue)

> **57 machine-checked theorems in Lean 4's trusted dependent-type kernel (`0 sorry`, `0` custom axioms, `0` external packages) proving *unbounded* (`∀ N ∈ ℕ`) multi-turn AI agent safety, relational two-execution non-interference, capability semilattice monotonicity, Two-Room Airlock semantic bandwidth starvation, Dolev-Yao Merkle tamper-impossibility, and CompCert-style optimizing policy-compiler semantic preservation (`PolicyAST → PolicyVM` bytecode) — extracted directly into a native x86-64 verified binary running at `2.10 million evals/sec`.**

| Interactive Portal | Description |
| :--- | :--- |
| **[Formal Architecture & Verified Compiler Overview](https://jdishongh3.github.io/proofgate-lean/)** | Dependent-type proof architecture, CompCert-style compiler pipeline, and 5-module theorem breakdown |
| **[Interactive Proof Explorer & Live PolicyVM Compiler Studio](https://jdishongh3.github.io/proofgate-lean/studio.html)** | Compile & optimize declarative AI security policies into `PolicyVM` opcodes, step through live stack execution, inject adversarial traces, toggle secret-payload non-interference, and inspect all kernel-verified axiom footprints |
| **[Kernel `#print axioms` Audit & Fuzzing Report](https://jdishongh3.github.io/proofgate-lean/report.html)** | Verbatim Lean 4 kernel `#print axioms` output, 57-theorem registry, verified bytecode disassembly, and 10,000-step differential fuzzing telemetry |

---

## Why `proofgate-lean` Beats Bounded Model Checking & Unit Tests

Unit tests check finite examples. Bounded model checkers verify traces up to depth $k$. Neither can rule out an attack at step $k+1$ or a compiler miscompilation bug in a policy engine.

**`proofgate-lean`** eliminates the entire class of specification, invariant, and compiler bugs using **Lean 4 (`v4.37.1`)**:

```
Declarative Policy AST (`PolicyExpr`)
         │
         ▼  [Theorem: `optimize_sound` — ∀ env e, eval(optimize e) = eval e]
Verified Algebraic Optimizer (`optimize`: constant fold, double-negation, identity)
         │
         ▼  [Theorem: `compileOpt_correct` — ∀ env e, execVM (compileOpt e) [] = some [eval e]]
Verified Linear Bytecode Emitter (`compile` -> 11-opcode `PolicyVM` bytecode)
         │
         ▼  [Theorem: `enterprisePolicy_vm_equiv_monitor` & `runVmTrace_preserves_safeState`]
Extracted Native x86-64 Binary (`.lake/build/bin/proofgate` — 2.10M evals/sec, 0 discrepancies)
```

---

## Five Kernel-Verified Formal Modules (`57 Theorems • 0 sorry`)

| Module | Theorems | Mathematical Guarantees Proven Inside Lean 4's Kernel |
| :--- | :---: | :--- |
| [`ProofGate/Lattice.lean`](ProofGate/Lattice.lean) | **21** | `Taint` join-semilattice (`join_comm`, `join_assoc`, `join_idem`), `Tier` meet-semilattice, monotonic `attenuate`, anti-taint-laundering, and **unbounded induction** `delegateChain_monotone` across ANY multi-agent delegation chain `List Capability` |
| [`ProofGate/StateMachine.lean`](ProofGate/StateMachine.lean) | **14** | **Unbounded induction (`∀ trace : List Action`)** proving exact natural-number budget conservation (`runTrace_budget_unbypassable`), Tier-3 HITL unbypassability, tainted context confinement, exact ledger accounting, and **relational two-execution non-interference** (`noninterference_secret_payload`) |
| [`ProofGate/PolicyCompiler.lean`](ProofGate/PolicyCompiler.lean) | **12** | **CompCert-style verified optimizing compiler**: `optimize_sound`, `execVM_append`, `compile_correct_general` (over arbitrary initial stacks `stk`), `compileOpt_correct`, zero stack-underflow safety, `enterprisePolicy_vm_equiv_monitor`, and `runVmTrace_preserves_safeState` |
| [`ProofGate/Airlock.lean`](ProofGate/Airlock.lean) | **5** | **Semantic Bandwidth Starvation** (`airlock_erases_remarks` — 0 axioms!), unconditional control-byte rejection, structural **soundness** (`airlock_sound`), zero-FP **completeness** (`airlock_complete`), and end-to-end Two-Room composition safety |
| [`ProofGate/Merkle.lean`](ProofGate/Merkle.lean) | **5** | **Dolev-Yao symbolic cryptography**: `foldPath_injective`, `merkle_leftmost_complete`, **Merkle tamper-impossibility** (`merkle_tamper_impossible`) over arbitrary tree depth under collision-resistant `H`, and append-only hash-chain immutability (`auditChain_tamper_impossible`) |

---

## Kernel-Checked `#print axioms` Footprint (`ProofGate/Audit.lean`)

Verified directly by `lake env lean ProofGate/Audit.lean` (`0 sorryAx`, `0` custom axioms):

- **Literally `0` axioms (`does not depend on any axioms`):**
  `Taint.join_comm`, `Taint.join_assoc`, `airlock_erases_remarks`
- **Purely constructive (`[propext]` only — not even `Classical.choice`!):**
  `attenuate_le_parent`, `attenuate_no_taint_laundering`, `delegateChain_monotone`, `runTrace_preserves_safeState`, `runTrace_budget_unbypassable`, `runTrace_all_committed_safe`, `noninterference_secret_payload`, `hostile_tainted_injection_blocked`, `airlock_rejects_control_bytes`, `airlock_sound`, `twoRoomStep_preserves_safeState`, `merkle_tamper_impossible`
- **Standard Lean core only (`[propext, Classical.choice]` / `[propext, Classical.choice, Quot.sound]`):**
  `optimize_sound`, `compile_correct_general`, `compileOpt_correct`, `enterprisePolicy_vm_equiv_monitor`, `runVmTrace_preserves_safeState`, `airlock_complete`, `merkle_leftmost_complete`, `auditChain_tamper_impossible`

---

## Verified Optimizing Compiler Output & Native Binary Benchmarks

Compiling `enterprisePolicyAST` folds redundant clauses (`15 → 11` opcodes) with proven equivalence to `isCompliant s a`:

```text
[0]  CMP_TIER_EQ ProofGate.Tier.t3Irrev
[1]  LOAD_HITL
[2]  OP_IMP
[3]  LOAD_TAINTED
[4]  CMP_TIER_GE ProofGate.Tier.t2Write
[5]  OP_AND
[6]  LOAD_HITL
[7]  OP_IMP
[8]  OP_AND
[9]  CHECK_BUDGET
[10] OP_AND
```

### Extracted Native Binary Performance (`./.lake/build/bin/proofgate fuzz`)
- **Differential Steps Evaluated:** `10,000` (Room-1 Airlock + Room-2 Compiled `PolicyVM` + Reference Spec + Delegation Attenuation)
- **Room-1 Airlock Blocks:** `5,310` (control-byte & domain smuggling) | **Room-2 Decisions:** `3,518` ALLOW / `1,172` DENY
- **VM vs. Spec Mismatches:** **`0 / 10,000`** | **Delegation Escalations:** **`0 / 10,000`**
- **Elapsed / Throughput:** **`4.77 ms` (`2,097,000 evals/sec`, `0.48 µs/eval`)**

---

## Quickstart (`Lean 4 v4.37.1`, Zero External Dependencies)

```bash
# 1. Kernel-verify all 57 theorems and compile native verified binary
lake build

# 2. Run Lean 4 kernel #print axioms audit (0 sorryAx, 0 custom axioms)
lake env lean ProofGate/Audit.lean

# 3. Execute the verified native CLI
./.lake/build/bin/proofgate compile   # AST -> optimized 11-opcode PolicyVM disassembly
./.lake/build/bin/proofgate demo      # 8-step Two-Room Airlock + PolicyVM adversarial trace
./.lake/build/bin/proofgate fuzz      # 10,000-step differential fuzzing @ 2.10M evals/sec
./.lake/build/bin/proofgate theorems  # Kernel-checked theorem registry
```

---

## Crowning the Vertical Enterprise AI Security Architecture

`proofgate-lean` anchors the formal-verification summit of Jacob William Dishongh's (**[@jdishongh3](https://github.com/jdishongh3)**) open-source vertical security architecture accompanying *The Trajectory Gap: Hostile Context, Agent Boundaries, and the New Doctrine of Enterprise AI Security* (149 pp., ISBN `979-8-1541-3749-9`) — complementing bare-metal assembly (`sigil-asm`, `anvil-asm`, `razor-asm`, `lattice-asm`), kernel/VM/wire engines (`agentcage`, `ironvm-c`, `laminar-cpp`, `bytewarden-java`), enterprise ERP (`mainframe-aegis`), post-quantum ZK & FHE (`zk-trajectory`, `quorum-pq`, `blindgate-fhe`, `trinity-pqc`, `vanguard-pq`) with **unbounded, kernel-checked Lean 4 mathematical proofs and a CompCert-style verified policy compiler**.
