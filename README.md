# `proofgate-lean` — Machine-Checked Lean 4 Formal Security Proofs & CompCert-Style Verified AI Policy Compiler

[![CI](https://github.com/jdishongh3/proofgate-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/jdishongh3/proofgate-lean/actions/workflows/ci.yml)
![Language](https://img.shields.io/badge/Lean%204-100.0%25%20Pure%20Lean%204.37.1-6366f1)
![Proofs](https://img.shields.io/badge/theorems-115%20kernel--checked%20(0%20sorry)-10b981)
![Axioms](https://img.shields.io/badge/custom%20axioms-0%20(%23print%20axioms%20106%2F106%20public)-38bdf8)
![Dependencies](https://img.shields.io/badge/dependencies-0%20external%20packages-00d4aa)
![License](https://img.shields.io/badge/license-MIT-blue)

> **115 machine-checked theorems (`106` public + `9` private helpers) in Lean 4's trusted dependent-type kernel (`0 sorry`, `0` custom axioms, `0` external packages, `105/106` public theorems zero-`Classical.choice`) proving *unbounded* (`∀ N ∈ ℕ`) multi-turn AI agent safety, sticky session-taint confinement, relational two-execution non-interference, capability semilattice monotonicity & authorization confinement, Two-Room Airlock semantic bandwidth starvation & covert Unicode/BiDi/Tag/Variation-Selector rejection, RFC 9162 domain-separated Dolev-Yao Merkle arbitrary-path forgery impossibility, and a CompCert-style verified linear $O(n)$ optimizing policy compiler + static bytecode stack verifier (`PolicyAST → PolicyVM` bytecode) — extracted directly into a native x86-64 verified binary running at `2.09 million dual-execution evals/sec`.**

| Interactive Portal | Description |
| :--- | :--- |
| **[Formal Architecture & Verified Compiler Overview](https://jdishongh3.github.io/proofgate-lean/)** | Dependent-type proof architecture, CompCert-style compiler pipeline, and 5-module theorem breakdown |
| **[Interactive Proof Explorer & Live PolicyVM Compiler Studio](https://jdishongh3.github.io/proofgate-lean/studio.html)** | Compile & optimize declarative AI security policies into `PolicyVM` opcodes, step through live stack execution, inject adversarial traces, toggle secret-payload non-interference, and inspect all kernel-verified axiom footprints |
| **[Kernel `#print axioms` Audit & Fuzzing Report](https://jdishongh3.github.io/proofgate-lean/report.html)** | Verbatim Lean 4 kernel `#print axioms` output across all 106 public theorems, 115-theorem registry, verified bytecode disassembly, and 10,000-step differential fuzzing telemetry |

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

## Five Kernel-Verified Formal Modules (`115 Theorems • 106 Public • 0 sorry`)

| Module | Theorems | Mathematical Guarantees Proven Inside Lean 4's Kernel |
| :--- | :---: | :--- |
| [`ProofGate/Lattice.lean`](ProofGate/Lattice.lean) | **29** | `Taint` join-semilattice, `Tier` total order & meet-semilattice, `Capability` poset (`le_antisymm`) & meet-semilattice (`attenuate_{comm,assoc,idem}`), anti-taint-laundering, and **unbounded induction** `delegateChain_monotone` across ANY multi-agent delegation chain `List Capability` |
| [`ProofGate/StateMachine.lean`](ProofGate/StateMachine.lean) | **22** | **Unbounded induction (`∀ trace : List Action`)** proving exact budget conservation (`runTrace_budget_unbypassable`), Tier-3 HITL unbypassability, sticky session-taint monotonicity (`runTrace_taint_monotone`), indirect prompt-injection blocking (`sticky_taint_injection_blocked`), exact event conservation & public-ledger accounting, `committedLog` relational non-interference, and capability authorization confinement (`delegateChain_never_expands_authority`) |
| [`ProofGate/PolicyCompiler.lean`](ProofGate/PolicyCompiler.lean) | **29** | **100% constructive (zero `Classical.choice`) CompCert-style verified optimizing compiler**: `optimize_sound` (const-fold, double-neg, idempotence, complements, vacuous `tierGe t0Read`), linear $O(n)$ `@[csimp]` codegen (`compile_eq_compileLinear`), `execVM_append` (0 axioms!), `compileOpt_correct`, verified **static bytecode stack verifier** (`verifyBytecode_sound`, `compileOpt_verifyBytecode`), `enterprisePolicy_vm_equiv_monitor`, and end-to-end Two-Room VM safety & non-interference (`twoRoomVm_noninterference`) |
| [`ProofGate/Airlock.lean`](ProofGate/Airlock.lean) | **17** | **Semantic Bandwidth Starvation** (`airlock_erases_remarks` — 0 axioms!), unconditional control-byte rejection, zero-allocation UTF-8 covert-channel scanner (C0/DEL/C1, BiDi, ALM, Line/Para Sep, Word Joiner, Variation Selectors, Unicode Tags) with proven zero-FP printable ASCII theorem, soundness/completeness, unbounded multi-turn Two-Room safety/taint/event-conservation, and end-to-end `twoRoom_noninterference` |
| [`ProofGate/Merkle.lean`](ProofGate/Merkle.lean) | **18** | **RFC 9162 domain-separated Dolev-Yao cryptography**: `foldPath_injective` & `merkle_root_injective` (0 axioms!), linear $O(D)$ `@[csimp]` path extraction (`findPath_eq_findPathFast`), general completeness (`merkle_any_leaf_complete`), **arbitrary-path forgery impossibility** (`merkle_verify_sound`), and unbounded-length hash-chain immutability (`auditChain_unbounded_tamper_impossible` — 0 axioms!) |

---

## Kernel-Checked `#print axioms` Footprint (`ProofGate/Audit.lean`)

Verified directly by `lake env lean ProofGate/Audit.lean` across **100% of all `106` public theorems** (`0 sorryAx`, `0` custom axioms, `105/106` zero-`Classical.choice`):

- **Literally `0` axioms (`29` public theorems — `does not depend on any axioms`):**
  `Taint.join_comm`, `Taint.join_assoc`, `Tier.le_trans`, `Tier.ge_t0Read`, `airlock_erases_remarks`, `runTwoRoomTrace_budgetCap_const`, `foldPath_injective`, `merkle_root_injective`, `auditChain_tamper_impossible`, `auditChain_unbounded_tamper_impossible`, `execVM_append`, `checkStackDepth_append`, ...
- **Purely constructive `[propext]` only (`66` public theorems — ZERO `Classical.choice`!):**
  `attenuate_le_parent`, `attenuate_no_taint_laundering`, `delegateChain_monotone`, `runTrace_preserves_safeState`, `runTrace_budget_unbypassable`, `runTrace_taint_monotone`, `sticky_taint_injection_blocked`, `noninterference_secret_payload`, `noninterference_committedLog`, `delegateChain_never_expands_authority`, `airlock_sound`, `twoRoom_noninterference`, `merkle_tamper_impossible`, AND **every single optimizing compiler & bytecode-verifier theorem** (`optimize_sound`, `compile_correct_general`, `compileOpt_correct`, `verifyBytecode_sound`, `compileOpt_verifyBytecode`, `enterprisePolicy_vm_equiv_monitor`, `runVmTrace_preserves_safeState`, `runTwoRoomVmTrace_preserves_safeState`, `twoRoomVm_noninterference`)!
- **Standard Lean core `[propext, Quot.sound]` (`10` public theorems):**
  `airlock_complete`, `merkle_leftmost_complete`, `merkle_verify_sound`, `merkle_any_leaf_complete`, `merkle_findPath_sound`, `compile_eq_compileLinear`, `leftmostPath_eq_linear`, `findPath_eq_findPathFast`, ...
- **Standard Lean core `[propext, Classical.choice, Quot.sound]` (`1` public theorem):**
  `ingestRawInput_rejects_covert` (via Lean stdlib `String.any` UTF-8 iterator)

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
- **Differential Steps Evaluated:** `10,000` (Room-1 Airlock + Room-2 Compiled `PolicyVM` + Reference Spec + Live Dual-Execution Non-Interference Shadow + `capPermits` Delegation Confinement)
- **Room-1 Airlock Blocks:** `5,620` (incl. `614` `MAX_STEP_COST` overflows + control-byte & tier-domain smuggling) | **Room-2 Decisions:** `1,991` ALLOW / `2,389` DENY (incl. `1,809` budget-cap blocks)
- **VM vs. Spec Mismatches:** **`0 / 10,000`** | **Non-Interference Diffs:** **`0 / 10,000`** | **Delegation Escalations:** **`0 / 10,000`**
- **Elapsed / Throughput:** **`4.79 ms` (`2,087,871 dual-execution evals/sec`, `0.48 µs/eval`)**

---

## Quickstart (`Lean 4 v4.37.1`, Zero External Dependencies)

```bash
# 1. Kernel-verify all 115 theorems and compile native verified binary
lake build

# 2. Run Lean 4 kernel #print axioms audit across 100% of all 106 public theorems (0 sorryAx, 0 custom axioms)
lake env lean ProofGate/Audit.lean

# 3. Execute the verified native CLI
./.lake/build/bin/proofgate compile   # AST -> optimized 11-opcode PolicyVM disassembly + static verifier
./.lake/build/bin/proofgate demo      # 8-step Two-Room Airlock + PolicyVM adversarial trace
./.lake/build/bin/proofgate fuzz      # 10,000-step differential fuzzing @ 2.09M dual-execution evals/sec
./.lake/build/bin/proofgate verify    # 23-check deterministic regression & self-test suite
./.lake/build/bin/proofgate theorems  # Kernel-checked theorem registry
```

---

## Crowning the Vertical Enterprise AI Security Architecture

`proofgate-lean` anchors the formal-verification summit of Jacob William Dishongh's (**[@jdishongh3](https://github.com/jdishongh3)**) open-source vertical security architecture accompanying *The Trajectory Gap: Hostile Context, Agent Boundaries, and the New Doctrine of Enterprise AI Security* (149 pp., ISBN `979-8-1541-3749-9`) — complementing bare-metal assembly (`sigil-asm`, `anvil-asm`, `razor-asm`, `lattice-asm`), kernel/VM/wire engines (`agentcage`, `ironvm-c`, `laminar-cpp`, `bytewarden-java`), enterprise ERP (`mainframe-aegis`), post-quantum ZK & FHE (`zk-trajectory`, `quorum-pq`, `blindgate-fhe`, `trinity-pqc`, `vanguard-pq`) with **unbounded, kernel-checked Lean 4 mathematical proofs and a CompCert-style verified policy compiler**.
