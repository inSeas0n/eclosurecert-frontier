# EClosureCert Trusted Computing Base (Anti-Goodhart Dual-TCB)

This document audits the exact Trusted Computing Base (TCB) of `eclosurecert-frontier` (`EClosureCert`, `arXiv:2610.35821`), reconciling `scripts/trust_audit.py` against Connectome `rc trust-audit boundary --exclude-dir neg` (`0`-LOC delta across all `36` source files, `0 sorry`, `beta_audit = 0.0%`).

---

## 1. Anti-Goodhart Dual-TCB Summary

Under our **Anti-Goodhart Dual-TCB** rule, vendored shared libraries (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v1.6.0`, DOI [`10.5281/zenodo.25638756`](https://doi.org/10.5281/zenodo.25638756), LF SHA-256 `aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1`, `246,695` B, `5,525` raw lines / `4,492` stripped code LOC) are **strictly excluded** from the project-owned Tier-1 denominator so vendored code can never artificially dilute the human-audited specification budget (`<= 5.00%`). Theorem `ec10_dual_tcb_dominance` in `Proofs/CompositionalSafety.lean` machine-checks that ex-vendor `<= 5.00%` strictly dominates full-repo `<= 5.00%`, and `ec10_anti_goodhart_gaming_detected` refutes the inclusive-only metric on a concrete `5,525`-LOC gaming witness.

### 4-Strata Project-Owned Accounting (Normative Tier-1 Budget)

| Stratum | Scope | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Stratum 1** | **Tier-1 Normative Spec** (`lean/EClosureCert/Spec/SecuritySpec.lean`) | `1` | **`47`** | **`0.5412%`** (`<= 5.00%`) |
| **Stratum 2** | **Tier-2 Models & Pillar Specs** (`Core.lean` + 5 `Spec/*.lean`) | `6` | `1,101` | `12.6785%` |
| **Stratum 3** | **Disjoint Lean Proofs, BugCerts & Harnesses** (`Proofs/*.lean`, `BugInjection/*.lean`, `EClosureCert.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`) | `18` | `4,916` | `56.6099%` |
| **Stratum 4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | `10` | `2,620` | `30.1704%` |
| **Total (Project)** | **4-Strata Project-Owned Total** | **`35`** | **`8,684`** | **`100.0000%`** |

### 5-Strata Full-Repository Sum & `rc trust-audit boundary` Reconciliation

| Accounting View | Stripped Code LOC | Formula / Reconciliation |
| :--- | :---: | :--- |
| **Stratum 5 (Vendored Canon, Excluded)** | `4,492` | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.6.0`, `PIN_VERIFIED`, `39` canon refs across `6/12` pillars, `0` duplicates) |
| **5-Strata Full-Repo Total** | **`13,176`** | `8,684 + 4,492 = 13,176` (full-repo Tier-1 ratio `47 / 13,176 = 0.3567%`) |
| **`rc trust-audit boundary` (`machine_verified_loc`)** | `10,556` | `47 + 1,101 + 4,916 + 4,492 = 10,556` across `26` positive Lean files (`0 sorry`, `0` boundary items) |
| **`rc trust-audit boundary` (`safe_host_loc`)** | `2,620` | Exact match across `10` Python files (`0` `eval`/`exec`/`shell=True`/`os.system` calls) |
| **LOC Delta (`scripts/trust_audit.py` vs. `rc`)** | **`0`** | `files_scanned = 36`, `total_loc = 13,176`, `beta_audit = 0.0%`, verdict `PASS_BOUNDARY_WITHIN_BUDGET` |

---

## 2. Transitive Tier-1 Import Closure

`lean/EClosureCert/Spec/SecuritySpec.lean` imports **strictly** `Vendor.ConstellationCoreSingle` and zero project-owned Tier-2 modules. Consequently, the **transitive project-owned Tier-1 import closure** equals `SecuritySpec.lean` alone: **`47` LOC (`0.5412%`)**.

All 12 normative `Prop` definitions in `SecuritySpec.lean` (`ValidEValSpec`, `CertifiedActionSpec`, `EClosureLawsSpec`, `CondRecertSpec`, `LooCrcValidSpec`, `ConvexContractionRateSpec`, `NonconvexCountUpdateSpec`, `ChargeAccountingSpec`, `RuebhOptimalSpec`, `RcebhSubsetValidSpec`, `RcebhLpDualOptSpec`, and `DualTcbDominanceSpec`) contain zero `ite` branches inside `Prop`, never call Tier-2 solver implementations in hypotheses, and have **0 orphaned predicates** (every predicate is discharged by universal theorems in `Proofs/` and mirrored in `lean/Challenge.lean`).

---

## 3. Hard-Negative Scanner Self-Tests (`8 / 8 PASS`)

`scripts/trust_audit.py` combines a primed-identifier / nested-comment / char-literal-aware Lean scanner with an AST + zero-exemption Python `tokenize` scanner and verifies all 8 hard-negative cases on every run (`--self-test`):

1. `anti_goodhart_vendor_excluded`: 600-LOC vendored canon cannot dilute a `20%` project-owned Tier-1 breach below `5%`.
2. `reject_lean_sorry_after_string_double_dash`: catches `sorry` on the same line after `"--"` inside a string literal.
3. `reject_lean_sorry_after_quote_char_literal`: catches `sorry` following an escaped quote character literal `'\"'`.
4. `reject_lean_hole_after_primed_ident`: primed identifier `s'` does not falsely open a character literal to mask `sorry`.
5. `reject_lean_native_decide_after_nested_comment`: catches `native_decide` after nested `/- ... /- ... -/ -/` block comments.
6. `reject_python_eval_after_string_literal`: catches `eval(...)` following a benign string containing `"eval(1)"`.
7. `reject_python_shell_true_and_os_system`: catches both `subprocess.run(..., shell=True)` and `os.system(...)` via tokenize + AST.
8. `accept_benign_python_string_literal`: confirms benign strings mentioning `eval()` or `os.system()` produce zero false positives.

---

## 4. Complete Per-File LOC Ledger (`artifacts/trust_boundary_report.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :--- | :---: |
| `lean/EClosureCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | `47` |
| `lean/EClosureCert/Core.lean` | Stratum 2 (Tier-2 Model) | `649` |
| `lean/EClosureCert/Spec/GeneralizedEClosure.lean` | Stratum 2 (Tier-2 Model) | `66` |
| `lean/EClosureCert/Spec/CrcRecertification.lean` | Stratum 2 (Tier-2 Model) | `97` |
| `lean/EClosureCert/Spec/NonconvexAndAccounting.lean` | Stratum 2 (Tier-2 Model) | `96` |
| `lean/EClosureCert/Spec/RandomizedEbh.lean` | Stratum 2 (Tier-2 Model) | `144` |
| `lean/EClosureCert/Spec/CompositionalSafety.lean` | Stratum 2 (Tier-2 Model) | `49` |
| `lean/EClosureCert/Proofs/GeneralizedEClosure.lean` | Stratum 3 (Disjoint Proofs) | `199` |
| `lean/EClosureCert/Proofs/CrcRecertification.lean` | Stratum 3 (Disjoint Proofs) | `381` |
| `lean/EClosureCert/Proofs/NonconvexAndAccounting.lean` | Stratum 3 (Disjoint Proofs) | `452` |
| `lean/EClosureCert/Proofs/RandomizedEbh.lean` | Stratum 3 (Disjoint Proofs) | `2,138` |
| `lean/EClosureCert/Proofs/CompositionalSafety.lean` | Stratum 3 (Disjoint Proofs) | `96` |
| `lean/EClosureCert/BugInjection/{B01..B08,All}.lean` | Stratum 3 (Disjoint Proofs, 9 files) | `347` |
| `lean/EClosureCert.lean` | Stratum 3 (Disjoint Proofs) | `56` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `397` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `410` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `440` |
| `python/{__init__,eclosure_engine,verify_parity,redteam_suite}.py` | Stratum 4 (Safe Host, 4 files) | `1,257` |
| `scripts/{__init__,channel1_connectome_eclosure_audit,trust_audit,verify_all}.py` | Stratum 4 (Safe Host, 4 files) | `1,163` |
| `tests/{test_eclosurecert,test_red_team}.py` | Stratum 4 (Safe Host, 2 files) | `200` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon, Excluded) | `4,492` |
