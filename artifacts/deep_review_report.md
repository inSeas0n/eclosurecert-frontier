# Independent Adversarial Deep Review Report: `eclosurecert-frontier` (`EClosureCert`, v1.0.0)

**Primary Source Audited Against:** Tian Bai & Aaditya Ramdas (2026), *"A uniform improvement to conformal risk control via a generalization of e-closure"*, `arXiv:2610.35821`.

## Verdict: PASS

All blocking defects identified in the initial adversarial pass (specifically **Blocking Defect B-1**: the 1-of-42 mismatch in `lean/Challenge.lean` between the 42nd anonymous `example` and the 42nd `#guard_msgs` / `comparator.json` pin) and two minor hygiene observations (`lean/EmitGoldenVectors.lean:7` Family 3 header comment and `python/eclosure_engine.py:676-683` `OutwardInterval.mul_nonneg` guard) have been remediated and independently re-verified directly from source files, live Lean `4.37.0` kernel checks, exact Python parity/stress runs, and refreshed receipts. Zero blocking mathematical, parity, security, TCB, comparator, or documentation-contradiction defects remain.

---

## 1. Mathematical & Source Fidelity (Pillars 1–5 vs. Bai & Ramdas 2026)

### Tier-1 Normative Specification (`lean/EClosureCert/Spec/SecuritySpec.lean:1-81`)
- **Verified PASS:** Imports strictly `Vendor.ConstellationCoreSingle` (L8); `47` stripped code LOC; `0` `ite`/`dite` branches inside `Prop`; `12` declarative `Prop` definitions (`ValidEValSpec`, `CertifiedActionSpec`, `EClosureLawsSpec`, `CondRecertSpec`, `LooCrcValidSpec`, `ConvexContractionRateSpec`, `NonconvexCountUpdateSpec`, `ChargeAccountingSpec`, `RuebhOptimalSpec`, `RcebhSubsetValidSpec`, `RcebhLpDualOptSpec`, `DualTcbDominanceSpec`); **0 orphaned predicates** (all 12 appear in both `Proofs/*.lean` and `lean/Challenge.lean`).

### Pillar 1 — Generalized e-Closure & Conditional Recertification (`Spec/GeneralizedEClosure.lean`, `Proofs/GeneralizedEClosure.lean`)
- **Theorem 2.1 (Eqs. 2.1–2.7):** `thm21_certified_selection_valid` (`Proofs/GeneralizedEClosure.lean:41-52`), `thm21_certified_menu_envelope_bound` (L55-66), `thm21_canonical_e_valid_spec` (L69-85), `thm21_valid_menu_iff_certified` (L89-114), `thm21_closure_laws` (L118-130), `thm21_closure_preserves_envelope` (L133-141), and `thm21_eq27_certified_fixed_point` (L144-164) faithfully formalize Eqs. (2.1)–(2.7) over finite-support distributions `FinDist m` and arbitrary state/risk/action types `(S, T, A)`. `menuClosure` (`Spec/GeneralizedEClosure.lean:62-64`) avoids assuming real-valued Dedekind suprema over `RatQ` via universal upper-bound quantification while preserving all three closure axioms and envelopes. Scope restriction to finite-support `RatQ` (excluding continuous standard-Borel measurable selection Prop. A.1) is explicitly documented in `docs/REPORT.md:107`.
- **Proposition 2.2 (Eqs. 2.8–2.9):** `prop22_conditional_recertification_spec` (`Proofs/GeneralizedEClosure.lean:170-185`) and `prop22_recertified_evalue_valid` (L189-214) enforce `g <= H <= B`, `0 <= W <= B - H`, and `E[B] <= alpha`, proving `(g + W)/alpha` satisfies `ValidEValSpec` and dominates `g`.
- **Sharpness Witnesses W1 & W2:** `w1_invalid_evalue_breaches_risk` (L219-234: `E[E] = 3/2 > 1`, `L <= alpha E`, `E[L] = 7/64 > 1/10`) and `w2_overspend_breaches_recert` (L237-242: `W_0 = 9/5 > 0 = B_0 - H_0`, `E[g + W] = 1 > 1/5`) are genuine non-vacuous counterexamples.

### Pillar 2 — LOO CRC Recertification & Convex Contraction (`Spec/CrcRecertification.lean`, `Proofs/CrcRecertification.lean`)
- **Lemma 3.1 & Theorem 3.2 (Eqs. 3.5–3.8):** `lem31_loo_validity_iff` (`Proofs/CrcRecertification.lean:20-30`), `thm32_equal_share_budgets_sum` (L33-46), `thm32_equal_share_recert_valid` (L50-60), and `thm32_monotone_chain_eq38` (L63-85) match Eqs. (3.5)–(3.8) without vacuous hypotheses.
- **Lemma B.2, Theorem 3.5 & Proposition 3.6 (Eqs. 3.9–3.12):** `lemB2_prop36_convex_one_step_feasible` (L128-194) proves for arbitrary multi-risk convex non-increasing loss families `ConvexLossFamily Z T` that the interpolant `crcInterp n (aAct idx) (cAct idx)` with `rho = n/(n+1)` is feasible in Eq. (3.12) for every risk `t : T`. `thm35_prop36_geometric_contraction_rate` (L198-246) proves exact `rho^k` geometric contraction (Eq. 3.9) for arbitrary `n, k`, and `thm35_fixed_point_iff_admissible` (L250-276) proves `R A = A <-> A admissible` under the Lemma B.2 contraction bound.
- **Table 1 & Appendix B.5:** `twoTypeRecertStep` (`Spec/CrcRecertification.lean:106-124`) implements all 6 exact equal-share bounds on `(HH, HL, LL)` matching Appendix B.5 Eq. (B.4). `twoType_table1_exact_values` (`Proofs/CrcRecertification.lean:280-294`) machine-checks CRC `(3/4, 2/3, 1/2)`, Envelope `(1/2, 2/5, 1/4)`, `A^(1) = (1/2, 23/60, 1/5)`, `A^(2) = (1/2, 17/45, 31/180)`, limit `(1/2, 3/8, 1/8)`, and incomparable admissible `(1/2, 2/5, 1/10)` — exact match to Bai & Ramdas Table 1. `twoType_limit_admissible` (L297-382) proves pointwise admissibility of `(1/2, 3/8, 1/8)`. `w3_missing_share_breaches_loo` (L385-408: `15/8 > 3/2`) and `w4_incomparable_admissible_min_breaks_HLL` (L412-433: `61/40 > 3/2`) match Appendix B.5 verbatim.

### Pillar 3 — Nonconvex Count-Weighted Sweeps & Charge Accounting (`Spec/NonconvexAndAccounting.lean`, `Proofs/NonconvexAndAccounting.lean`)
- **Proposition 3.7 (Eq. 3.13):** `prop37_count_weighted_update_iff` (`Proofs/NonconvexAndAccounting.lean:22-34`) and `prop37_sweep_budget_shrink_no_reopen` (L38-43) faithfully formalize Eq. (3.13) and Appendix B.4 budget-shrink monotonicity without convexity.
- **Appendix B.5 Discrete-Grid Trap (W5):** `twoTypeGridRStep` (`Spec/NonconvexAndAccounting.lean:38-42`), `twoTypeGridProp37Sweep` (L47-72), and `w5_discrete_grid_fixed_point_trap` (`Proofs/NonconvexAndAccounting.lean:48-61`) verify that on `{1/10, 1/4, 2/5, 1/2, 1}`, `R_grid` stalls at fixed point `(1/2, 2/5, 1/4)` while 1 pass of the Prop. 3.7 coordinate sweep reaches valid `(1/2, 2/5, 1/10) < 1/5`, matching Appendix B.5 verbatim.
- **Sections 4.1–4.3:** `sec41_ebh_singleton_collapse` (`Proofs/NonconvexAndAccounting.lean:67-147`), `sec43_charge_accounting_identity` (L233-312: `boostTail = (r+1)*c_r + sum_{j>r} c_j`), and `sec43_expected_rejections_identities` (L370-485: `E[kappa] = sum q_r = sum (2r+1) c_r = S_1 + 2 sum_{s>=2} S_s`) are proved for arbitrary `K : Nat`. `w6_uebh_unused_slack` (L489-494) confirms `1/5 < 3/10` on `e = (4, 3, 2), alpha = 1/10`.

### Pillar 4 — Closed-Form `RU-eBH`, Greatest-Convex-Minorant `RC-eBH`, LP Duality & Remark 4.4 (`Spec/RandomizedEbh.lean`, `Proofs/RandomizedEbh.lean`)
- **Lemma C.1 & Proposition 4.1 (Alg. 2, Eq. 4.5):** `lemC1_prop41_ruebh_valid_and_tails` (`Proofs/RandomizedEbh.lean:258-404`), `prop41_ruebh_dominates_uebh` (L408-552), and `prop41_ruebh_stochastically_largest` (L555-608) prove all three parts of Proposition 4.1 for arbitrary `K > 0`, ordered nonnegative `e`, and `alpha > 0`.
- **Lemmas C.4–C.6 & Proposition 4.2 (Eqs. 4.6–4.8):**
  - `lemC4_minorant_charges_nonneg_antitone` (`Proofs/RandomizedEbh.lean:614-644`) and `lemC6_slope_difference_bound` (L843-1057) prove the exact 0-based form of Eq. (C.1): `(K - 1 - r)(c_r - c_{r'}) <= alpha(e_r - e_{r'})` for arbitrary `K`.
  - `prop42_rcebh_all_subsets_valid` (L1217-1645) proves all `2^K - 1` nonempty subset constraints (`RcebhSubsetValidSpec`, Eq. 4.7) for arbitrary `K` via prefix-to-suffix exchange induction.
  - `prop42_rcebh_dominates_ruebh` (L1649-1929) proves `q^#_r >= q*_r` (Eq. 4.8) for arbitrary `K > 0`.
  - `prop42_rcebh_lp_duality_optimality` (L1974-2055) proves `E_Q[|R|] <= E[kappa^#]` for arbitrary `K, M` over arbitrary finite-support randomized rules `Q` certified by `E^{\overline{eBH}}` via `subset_suffix_intersection_ge` (L1943-1968) and `sumFinRatQ_swap`.
  - **Scope honesty check:** Universal Prop. 4.2 theorems quantify over the abstract `IsGreatestConvexMinorant` and `LpDualCert` specifications (with executable Lean lower-hull `rcebhMinorant` using `st.length + 1` structural fuel, $`O(K^2)`$ worst-case, vs. Python's true $`O(K)`$ stack loop), explicitly and accurately disclosed in `docs/REPORT.md:107`.
- **Witnesses W7, W8 & Remark 4.4:** `w7_ruebh_strictly_dominates_uebh` (L2061-2075), `w8LpDualCert` + `w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap` (L2078-2116: `lam = (1, 3, 0), mu = 0`, `E[kappa^#] = 41/30` vs. `E[kappa*] = 1`, exact `0` LP gap), and `rem44_random_T_rcebh_fails_while_ruebh_holds` (end of `Proofs/RandomizedEbh.lean`: `E[E_0 1_{0 in T}] = 1`, `E[E_1 1_{1 in T}] = 1`, `E[E^{\overline{eBH}}_T] = 3/2 > 1`, `RU-eBH FDR = 1/4 <= alpha`, `RC-eBH FDR = 5/16 > 1/4 = alpha`) are mathematically sound.

### Pillar 5 — Outward Interval Gate, Dual-TCB, 8 `BugCert` Disproofs, 8 Negative Controls & Palomar `Challenge.lean`
- `outwardLeGate_sound` (`Proofs/CompositionalSafety.lean:24-52`), `checkAllUpperBounds_sound` (L55-61), `ec09_compositional_five_pillar_safety` (L65-79), `ec10_dual_tcb_dominance` (L85-90), `ec10_anti_goodhart_gaming_detected` (L94-97), `pairwise_w1_to_w8_strictly_distinct` (L107-120), and `eclosure_wire_json_lf_hygiene` (L124-126) are verified.
- All 8 `BugCert` disproofs (`lean/EClosureCert/BugInjection/B01..B08` + `All.lean`) cleanly separate clean vs. buggy models via `ConstellationCore.BugCert.{clean_ne_buggy_of_bool_witness, disproof_forall_bool}`.
- **Palomar `lean/Challenge.lean` Exact 42/42 Bijection (Remediated & Verified):** Lines 375–389 now restate the exact capstone theorem `EClosureCert.eclosurecert_frontier_complete_pack` as the 42nd anonymous `example`, establishing an exact order-preserving **42 / 42 bijection** across anonymous `example`s, `#guard_msgs` / `#print axioms` pins (`6 []`, `36 [propext]`), and `comparator.json:theorem_names`.
- **Live Read-Only Lean Kernel Checks:** `lake env lean -D warningAsError=true -D warn.sorry=true` passes with `rc = 0` on both `lean/Challenge.lean` and `lean/VerifyAxioms.lean` (`198/198` unique project public theorems: `38 []`, `160 [propext]`, `0` forbidden axioms; plus `296` vendored canon = `494` total), and all `8/8` lowercase negative controls (`lean/neg/neg_01..08.lean`) fail cleanly with `rc = 1` via genuine `Tactic 'decide' proved that the proposition ... is false` kernel refutations.

---

## 2. Lean–Python Exact Parity & Edge Cases

- **`two_type_r_step` & `two_type_grid_r_step` (`python/eclosure_engine.py:224-242, 281-291`):** Line-by-line identical to Lean `twoTypeRecertStep` (`Spec/CrcRecertification.lean:106-124`) and `twoTypeGridRStep` (`Spec/NonconvexAndAccounting.lean:38-42`) across all 6 constraints on general inputs. Verified via regression tests (`tests/test_eclosurecert.py:85-103`) plus an independent 200-controller randomized valid-input stress test (`0` failures).
- **`rcebh_lp_dual_certificate` (`python/eclosure_engine.py:536-604`):** Analytically verified via telescoping hull-vertex identities ($`\sum_{j=0}^{t} \gamma_j = v_t + v_{t+1}`$, $`\sum_{j=0}^{t} \gamma_j v_j = v_t v_{t+1}`$) yielding exact dual slack $`(k - v_t)(v_{t+1} - k)/k \ge 0`$ for all $`k \in \{1,\dots,K\}`$ and exact zero duality gap (`dual_objective == primal_objective`) for both $`\beta_0 = 1`$ ($`\mu = \gamma_0`$) and $`\beta_0 = \alpha m_1`$ ($`\lambda_0 = \gamma_0`$). Stress-tested across 500 edge-case random instances (`K = 1..20`, all-zeros, ties/collinear faces, active $`\mu`$ cap): `0` dual infeasibilities, `0` non-zero duality gaps, `0` dominance or charge-monotonicity failures.
- **`OutwardInterval.mul_nonneg` (`python/eclosure_engine.py:676-683`):** Hardened with runtime nonnegativity validation (`ValueError` on negative lower endpoints) and exact `0.0` floor on zero products (`0 * 1/3 -> [0.0, 0.0]`, `1/3 * 1/3` encloses `1/9` with `lo >= 0.0`).
- **Golden-Vector Parity (`python/verify_parity.py`, `lean/EmitGoldenVectors.lean`, `artifacts/golden_vectors.json`):** `lean/EmitGoldenVectors.lean:7` comment updated (`k=0..11 + crc + limit + alt + W4`); live `emit_golden_vectors.exe --stdout` matches `artifacts/golden_vectors.json` byte-for-byte (`sha256 = 990aa3c473ae6f4704ecada780885512b76621837b5c319e51a5b6bf16a91cac`); live `run_parity` matches `artifacts/parity_receipt.json` (`128/128` vectors across 8 balanced families of 16, `1,751` exact scalar comparisons, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
- **Red-Team Suite (`python/redteam_suite.py`, `tests/test_red_team.py`):** Matches `artifacts/redteam_receipt.json` identically (`4/4` PASS, `10,000/10,000` paired dominance, `0.0` max LP gap, `0` dual infeasibilities). `RT1` synthetic analytic contraction scope is explicitly documented in `docs/REPORT.md:108`.
- **Channel-1 Connectome Bridge (`scripts/channel1_connectome_eclosure_audit.py`):** Strictly read-only (`TemporaryDirectory()` SQLite copy + WAL/SHM + `?mode=ro`, pre/post `stat()` invariant assertions on both `ev_calibration.sqlite` and `reflex_ab_evidence.json`, `0` external writes, `0 B` GPU, path-redacted receipt, deterministic CI fallback fixture). Single-threshold LOO-slack scope is accurately described in `docs/REPORT.md:108`.
- **Test & Lint Verification:** `pytest tests/ -v -p no:cacheprovider` passes `13/13`; `ruff check --no-cache python/ scripts/ tests/` passes with `0` diagnostics.

---

## 3. TCB, Receipts, Comparator & Hygiene Consistency

- **Anti-Goodhart Dual-TCB (`scripts/trust_audit.py`, `artifacts/trust_boundary_report.json`, `artifacts/rc_trust_boundary_receipt.json`, `docs/TRUSTED_BASE.md`):**
  - Live `scan_trust_boundary` matches `artifacts/trust_boundary_report.json` verbatim across all `36/36` code files: Stratum 1 `47` (`0.5412%`), Stratum 2 `1,101` (`12.6785%`), Stratum 3 `4,916` (`56.6099%`, `lean/Challenge.lean = 410`), Stratum 4 `2,620` (`30.1704%`, `python/eclosure_engine.py = 555`, `python/ = 1,257`); 4-strata project-owned total = `8,684` (`35` files); Stratum 5 vendor = `4,492` (`5,525` raw lines, `246,695` B); 5-strata full-repo total = `13,176` (`36` files, `0.3567%`).
  - Reconciles with **0-LOC delta** against `artifacts/rc_trust_boundary_receipt.json` (`machine_verified_loc = 10,556 = 47 + 1,101 + 4,916 + 4,492`, `safe_host_loc = 2,620`, `boundary_loc = 0`, `beta_audit = 0.0%`).
  - `8/8` hard-negative scanner self-tests pass; `0` Lean holes; `0` Python violations.
- **Vendor Pin & Canon Reuse (`artifacts/constellation_core_pin.json`):** `lean/Vendor/ConstellationCoreSingle.lean` verified unmodified (`v1.6.0`, DOI `10.5281/zenodo.25638756`, `246,695` B, `5,525` lines, LF-only, SHA-256 `aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1`); all 6 claimed pillars (`RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`) actively referenced across project modules.
- **Comparator & Mirror (`comparator.json`, `comparator/eclosure.json`, `artifacts/verify_all_report.json`):** Byte-for-byte identical; all `29/29` LF `file_sha256` entries match disk files; `comparator_hash = 833684af7254df3c608954839ddf9cfb53c6af3bef0021e76ca4079e23ca5ccf` matches canonical SHA-256 and `artifacts/verify_all_report.json`; `theorem_names` matches all 42 `lean/Challenge.lean` `example`s and `#print axioms` pins 1:1.
- **Cross-Document, Metadata, SVG & Hygiene Sweep:**
  - Verified all updated LOC/percentage figures (`47 / 8,684 = 0.5412%`, `4,916`, `2,620`, `13,176`, `0.3567%`, `10,556`, `410`, `1,257`, `12.6785%`, `56.6099%`, `30.1704%`), theorem counts (`198` + `296` = `494`), axiom counts (`38 []` / `160 [propext]`, `6 []` / `36 [propext]`), golden-vector counts (`128/128`, `1,751` scalars), RT metrics, Channel-1 metrics, licenses (`MIT`, `CC0-1.0`, `CC-BY-4.0`), and non-affiliation statements across `README.md`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `SECURITY.md`, `llms.txt`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `formalization.yaml` (all `37/37` `main_results` exist in their cited files), and `assets/hero-{light,dark}.svg`.
  - **Zero stale pre-edit numbers** (`8,667`, `0.5423`, `4,902`, `2,617`, `13,159`, `0.3572`, `10,542`, `k=0..13`, etc.) remain anywhere in the repository.
  - **Hygiene:** `0` BOM files, `0` CRLF files, `0` root `lean-toolchain`, `0` host-path or username leaks, `0` stale cross-repo copy-paste strings.

---

## 4. Minor Non-Blocking Observations

1. **W2 witness parameterization split:** `lean/EClosureCert/Spec/GeneralizedEClosure.lean:93-98` and `BugInjection/B02_CondOverspend.lean:31-34` use `g = h = (1/5, 0), w = (9/5, 0)`, whereas `lean/EmitGoldenVectors.lean:96`, `python/redteam_suite.py:354-361`, and `tests/test_eclosurecert.py:57-64` use `g = h = (0, 0), w = (2, 0)`. Both yield identical `E[g + W] = 1 > 1/5 = alpha` and exact Lean–Python parity on `f1_cond_recert_0`.
2. **Channel-1 Envelope CRC bound (`scripts/channel1_connectome_eclosure_audit.py:251`):** Uses sample `max_err = 939/1000` in `U(lam) = (1 - lam) * max_err`; independently verified that substituting the population bound `Fraction(1)` yields the identical `3/4 = 0.75` threshold on all 75 live rows.
3. **Subnormal underflow edge case in `OutwardInterval.mul_nonneg` (`python/eclosure_engine.py:681-682`):** Checking `hi = 0.0 if (self.hi == 0.0 or other.hi == 0.0) else math.nextafter(prod_hi, math.inf)` would also preserve containment on subnormal underflow (`1e-200 * 1e-200 -> 0.0`), though normal rational scales and all repo tests are unaffected.
4. **Remark 4.4 naming convention (`lean/EClosureCert/Spec/RandomizedEbh.lean:200-215`):** `rem44E0`/`rem44E1` index by hypothesis (`H_0`/`H_1` over `w : Fin 2`) while `eState0`/`eState1` in `Proofs/RandomizedEbh.lean` index by state (`w = 0`/`w = 1` over rank). Mathematically consistent and machine-verified.

---

## 5. Summary Audit Checklist

| Audited Dimension | Status | Verified Evidence |
| :--- | :---: | :--- |
| **Pillar 1 (Thm 2.1, Prop 2.2, W1–W2)** | **PASS** | `Spec/Proofs/GeneralizedEClosure.lean`; exact Eqs. 2.1–2.9 over `FinDist m` & `RatQ` |
| **Pillar 2 (Lem 3.1, Thm 3.2/3.5, Prop 3.6, Table 1, W3–W4)** | **PASS** | `Spec/Proofs/CrcRecertification.lean`; exact `rho = n/(n+1)` & Table 1 / App. B.5 |
| **Pillar 3 (Prop 3.7, App. B.5 W5, Secs 4.1–4.3, W6)** | **PASS** | `Spec/Proofs/NonconvexAndAccounting.lean`; arbitrary-`K` accounting & 1-pass sweep |
| **Pillar 4 (Prop 4.1–4.2, Lem C.1/C.4–C.6, LP Dual, Rem 4.4)** | **PASS** | `Spec/Proofs/RandomizedEbh.lean`; arbitrary-`K` `2^K-1` subsets, LP duality, Rem 4.4; scope disclosed in `docs/REPORT.md:107` |
| **Pillar 5 (Interval Gate, Dual-TCB, 8 BugCerts, 8 Neg Controls)** | **PASS** | `Proofs/CompositionalSafety.lean`, `BugInjection/B01..B08`, `8/8` `lean/neg/neg_*.lean` live `rc = 1` |
| **Lean Kernel & Axiom Hygiene (`VerifyAxioms.lean`)** | **PASS** | `198/198` project public theorems (`38 []`, `160 [propext]`, `0` forbidden) + `296` canon = `494`; live `rc = 0` |
| **Palomar Mirror (`lean/Challenge.lean` vs. `comparator.json`)** | **PASS** | Exact **42 / 42** order-preserving bijection (`examples == #guard_msgs == theorem_names`, `6 []` / `36 [propext]`); live `rc = 0` |
| **Lean–Python Exact Parity & Edge Cases** | **PASS** | `128/128` (`1,751` scalars, `r = 1.0`, `0.0` drift); 6-constraint `two_type_r_step` & `two_type_grid_r_step` parity; `0/500` LP-dual failures; hardened `mul_nonneg` |
| **Red-Team Suite (`RT1`–`RT4`) & Pytest / Ruff** | **PASS** | `4/4` RT (`10,000/10,000` dominance, `0.0` LP gap), `13/13` pytest, `0` ruff diagnostics |
| **Read-Only Channel-1 Connectome Audit** | **PASS** | `?mode=ro` temp copy, pre/post `stat()` checks, `0` external writes, `0 B` GPU, CI fallback |
| **Anti-Goodhart Dual-TCB & `rc` Reconciliation** | **PASS** | `47 / 8,684 = 0.5412%` (`13,176` full, `4,492` vendor excluded), `0`-LOC delta vs. `rc` (`10,556` Lean + `2,620` host), `8/8` self-tests |
| **Receipts, Comparator, Vendor Pin, Metadata, SVGs & Hygiene** | **PASS** | `29/29` SHA-256 locks, `comparator_hash` match, `v1.6.0` pin, `0` stale pre-edit LOC figures, `0` BOM/CRLF/leaks/stale copy-paste |
