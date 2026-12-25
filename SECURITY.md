# Security Policy

## Scope & Defensive-Only Verification Posture

`EClosureCert` (`eclosurecert-frontier`) is a defensive-only formal verification and cross-language parity repository certifying generalized e-closure, iterative conformal risk control (CRC) recertification, nonconvex count-weighted coordinate sweeps, and randomized e-BH (`RU-eBH` / `RC-eBH`) algorithms (`arXiv:2610.35821`) in Pure-`Init` Lean `4.37.0` paired with a stdlib-only exact-rational and outward-interval Python reference engine.

- **Fail-closed numerical gate:** The Pillar 5 outward IEEE-754 interval gate (`outwardLeGate` / `outward_le_gate`) rejects floating-point sign-flip mirages (`fl(lhs) <= fl(rhs)` when exact `lhs > rhs`) by returning `UNRESOLVED_NUMERICAL` and blocking unverified certification.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_eclosure_audit.py` operates strictly read-only (`?mode=ro` over a temporary copy of `ev_calibration.sqlite` and read-only `reflex_ab_evidence.json`, `0` mutations to external state, `0 B` GPU) and emits path-redacted receipts.
- **Zero external network calls:** All Lean proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `EClosureCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
