# Security Policy & Responsible Disclosure

## Scope (`proofgate-lean`)

**`proofgate-lean`** ([https://github.com/jdishongh3/proofgate-lean](https://github.com/jdishongh3/proofgate-lean)) is part of the `@jdishongh3` Sovereign Security Architecture, providing zero-dependency Lean 4 mechanized formal security proofs (`57` kernel-checked theorems, `0 sorry`, `0` custom axioms) and a CompCert-style verified optimizing AI policy compiler (`PolicyExpr` -> `PolicyVM`).

## Covered Security Boundaries

- Lean 4 kernel-verified safety, budget conservation, non-interference, semilattice monotonicity, and compiler equivalence theorems under `ProofGate/`
- Native extracted `PolicyVM` evaluator and differential verifier

## Reporting a Vulnerability

If you discover a soundness gap, axiom leak, extraction mismatch, or compiler discrepancy, please report it privately via GitHub Security Advisories:

- **Preferred Channel:** [https://github.com/jdishongh3/proofgate-lean/security/advisories/new](https://github.com/jdishongh3/proofgate-lean/security/advisories/new)
- **Target Response:** Initial acknowledgment within **48 hours** and coordinated disclosure upon verified fix.
