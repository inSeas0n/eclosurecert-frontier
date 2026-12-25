# EClosureCert-Frontier: Pure-`Init` Lean `4.37.0` Formal Verification of Generalized e-Closure, Conformal Risk Control Recertification, and Randomized e-BH

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))  
**AI Verification Assistance:** Gemini 4 Neon (XHigh)  
**Primary Reference Formalized:** Tian Bai and Aaditya Ramdas (2026), *"A uniform improvement to conformal risk control via a generalization of e-closure"*, [`arXiv:2610.35821`](https://arxiv.org/abs/2610.35821)  
**Version:** `v1.0.0` (Pure-`Init` Lean `4.37.0`, `ConstellationCore v1.6.0`, `0 B` GPU)

---

## Abstract

We present **EClosureCert-Frontier** (`#90`), a machine-checked formal verification and stdlib-only exact-rational reference implementation of the generalized e-closure framework, iterative conformal risk control (CRC) recertification, and randomized e-Benjamini–Hochberg (`RU-eBH` / `RC-eBH`) procedures introduced by Bai and Ramdas (2026) [1]. Built strictly in Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) on top of verbatim vendored `ConstellationCore v1.6.0` (consuming `6 / 12` pillars: `RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, and `BugCert`; `39` canon references, `0` duplicate candidates), the repository proves **198** project-owned public theorems (`38 []` + `160 [propext]`) alongside **296** vendored canon theorems (**494** total), mirrors **42** headline results in `lean/Challenge.lean`, disproves **8 / 8** assumption-violation and naive-algorithm models via `BugCert` (`B01`–`B08`), refutes **8 / 8** lowercase negative controls in `lean/neg/`, verifies **128 / 128** balanced Lean-emitted golden vectors bit-for-bit against stdlib-only `python/eclosure_engine.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `0.0` LP duality gap), passes **4 / 4** red-team classes (`RT1`–`RT4`, including `10,000` paired Monte Carlo realizations with `0` dominance violations), and executes a strictly read-only dual Channel-1 Connectome audit (`0` external writes, `0 B` GPU) under an Anti-Goodhart Dual-TCB Tier-1 specification boundary of **`0.5412%`** (`47 / 8,684` project-owned LOC; `0`-LOC delta against `rc trust-audit boundary`).

---

## 1. Introduction & Background

E-values provide a flexible, assumption-lean foundation for hypothesis testing and multiple testing under arbitrary dependence [6]. Applying the Benjamini–Hochberg (BH) threshold structure [7] to e-values yields the e-BH procedure of Wang and Ramdas (2022) [3], which controls the false discovery rate (FDR) under arbitrary dependence across hypotheses. Because e-BH is often conservative when e-values have discrete or sub-unit mass, Xu and Ramdas (2023) [4] introduced external randomization (`U-eBH`) to strictly increase power while preserving finite-sample FDR control, and Xu et al. (2025) [5] unified FDR control via the **e-closure** principle—showing that any FDR-controlling rule can be characterized by a valid e-collection and closed without losing FDR control (strictly improving non-closed rules).

In parallel, Angelopoulos et al. (2024) [2] introduced **Conformal Risk Control (CRC)** to extend split conformal prediction from binary miscoverage to bounded monotone loss functions $`\ell(z, \lambda) \in [0, B]`$ under finite-sample exchangeability. Standard CRC bounds the unobserved test loss by the global constant $`B`$, leaving systematic unused risk budget whenever worst-case losses are smaller than $`B`$ or whenever calibration configurations admit sharper leave-one-out (LOO) trade-offs.

Bai and Ramdas (2026) [1] unify both strands through **generalized e-closure** (Section 2) and **conditional recertification** (Proposition 2.2). Instantiated on finite exchangeable augmented multisets (Section 3), conditional recertification yields **Recertified CRC** (Algorithm 1, Theorem 3.2), which uniformly (pointwise weakly, and strictly whenever unused risk slack permits) improves CRC and envelope CRC at a geometric contraction rate $`\rho = n / (n + 1)`$ under convex losses (Theorem 3.5, Proposition 3.6) and generalizes to nonconvex losses via count-weighted coordinate sweeps (Proposition 3.7). Instantiated on multiple testing with independent external randomization (Section 4), generalized e-closure yields closed-form **Recertified U-eBH (`RU-eBH`)** (Proposition 4.1, Algorithm 2), which stochastically dominates `U-eBH` [4] and achieves optimality in the singleton-e-value menu, and $`O(K)`$ greatest-convex-minorant **Recertified Closed e-BH (`RC-eBH`)** (Proposition 4.2), which dominates `RU-eBH`, maximizes expected rejections over all rules certified by the closed e-BH e-collection (established via exact LP duality in our formalization), and notes in Remark 4.4 that the `RU-eBH` argument extends to random null sets $`T`$ whereas the `RC-eBH` mean-e-collection argument does not.

---

## 2. Five-Pillar Formal Architecture (`lean/EClosureCert/`)

All formalizations are strictly Pure-`Init` Lean `4.37.0` (`moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`) with `lake_dir = "lean"` and zero external dependencies beyond verbatim vendored `ConstellationCoreSingle.lean v1.6.0` (DOI `10.5281/zenodo.25638756`, SHA-256 `aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1`).

### 2.1 Tier-1 Normative Specification (`SecuritySpec.lean`, `47` LOC, `0.5412%`)

`lean/EClosureCert/Spec/SecuritySpec.lean` imports strictly `Vendor.ConstellationCoreSingle` and defines **12 pure declarative `Prop` specifications** with zero `ite` branches and zero orphaned definitions: `ValidEValSpec`, `CertifiedActionSpec`, `EClosureLawsSpec`, `CondRecertSpec`, `LooCrcValidSpec`, `ConvexContractionRateSpec`, `NonconvexCountUpdateSpec`, `ChargeAccountingSpec`, `RuebhOptimalSpec`, `RcebhSubsetValidSpec`, `RcebhLpDualOptSpec`, and `DualTcbDominanceSpec`.

### 2.2 Pillar 1 — Generalized e-Closure & Conditional Recertification (`Proofs/GeneralizedEClosure.lean`)

Formalizes Theorem 2.1 and Proposition 2.2 of Bai and Ramdas (2026) [1] over arbitrary finite-support distributions `FinDist m` and arbitrary state/risk/action types `(S, T, A)`:

- `thm21_certified_selection_valid` & `thm21_certified_menu_envelope_bound`: Every selection from certified menu $`\mathcal{C}_\alpha(E)`$ and its envelope $`g_{s,t}`$ satisfy $`\mathbb{E}_P[L_t(s, a; X)] \le \alpha_t(s)`$ (Eqs. 2.1, 2.6).
- `thm21_canonical_e_valid_spec` & `thm21_valid_menu_iff_certified`: Bidirectional characterization proving a menu $`M`$ with envelope $`g`$ is valid if and only if $`M \subseteq \mathcal{C}_\alpha(E)`$ for some valid e-collection $`E`$, via canonical e-values $`E^M_{s,t} = g_{s,t} / \alpha_t(s)`$.
- `thm21_closure_laws`, `thm21_closure_preserves_envelope`, & `thm21_eq27_certified_fixed_point`: Loss closure is extensive, monotone, and idempotent (`EClosureLawsSpec`), preserves envelopes, and satisfies $`M = \mathcal{C}_\alpha(E^M)`$ (Eqs. 2.5, 2.7).
- `prop22_conditional_recertification_spec` & `prop22_recertified_evalue_valid`: Formalizes Proposition 2.2 (Eqs. 2.8–2.9) via the sufficient pointwise conditional-budget conditions $`g \le H \le B`$, $`0 \le W \le B - H`$, and $`\mathbb{E}[B] \le \alpha`$, proving that recertified e-values $`(g + W)/\alpha`$ remain valid.
- **Sharpness Witnesses `W1`, `W2`:** `w1_invalid_evalue_breaches_risk` ($`\mathbb{E}[E] = 3/2 > 1`$ yields certified risk $`7/64 > 1/10 = \alpha`$) and `w2_overspend_breaches_recert` (overspending $`W > B - H`$ yields $`\mathbb{E}[g+W] = 1 > 1/5 = \alpha`$).

### 2.3 Pillar 2 — LOO CRC Recertification & Convex Contraction (`Proofs/CrcRecertification.lean`)

Formalizes Section 3 and Appendix B of Bai and Ramdas (2026) [1]:

- `lem31_loo_validity_iff`: Uniform-permutation risk control $`T_A(S)/(n+1) \le \alpha`$ holds if and only if $`\sum_{i=1}^{n+1} \ell(z_i, A(S \setminus \{z_i\})) \le (n+1)\alpha`$ (`LooCrcValidSpec`, Eq. 3.5).
- `thm32_equal_share_budgets_sum`, `thm32_equal_share_recert_valid`, & `thm32_monotone_chain_eq38`: Equal-share recertified budgets $`r_i + \Delta_A(S)/(n+1)`$ sum identically to $`(n+1)\alpha`$, preserving exact LOO validity and yielding the monotone improvement chain $`A^{(k+1)} \le A^{(k)} \le A_{\mathrm{env}} \le A_{\mathrm{CRC}}`$ (Eqs. 3.6–3.8).
- `lemB2_prop36_convex_one_step_feasible`, `thm35_prop36_geometric_contraction_rate`, & `thm35_fixed_point_iff_admissible`: For arbitrary multi-risk convex non-increasing loss families, the convex interpolant $`\rho A + \frac{1}{n+1} C`$ with $`\rho = n/(n+1)`$ is feasible in Eq. (3.12), yielding exact geometric decay $`(A^{(k)} - A^\infty) \le \rho^k (A^{(0)} - A^\infty)`$ (`ConvexContractionRateSpec`, Eq. 3.9) and proving $`R(A) = A \iff A`$ is pointwise admissible (Theorem 3.5, Proposition 3.6).
- `twoType_table1_exact_values`, `twoType_limit_admissible`, `w3_missing_share_breaches_loo`, & `w4_incomparable_admissible_min_breaks_HLL`: Machine-checks Table 1 iterates $`A^{(1)} = (1/2, 23/60, 1/5)`$ and $`A^{(2)} = (1/2, 17/45, 31/180)`$, proves pointwise admissibility of limit $`(1/2, 3/8, 1/8)`$, refutes omitting the $`1/(n+1)`$ equal-share factor (`W3`, total $`15/8 > 3/2`$), and proves the pointwise minimum $`(1/2, 3/8, 1/10)`$ of incomparable admissible controllers violates multiset `HLL` ($`61/40 > 3/2`$, `W4`).

### 2.4 Pillar 3 — Nonconvex Sweeps & Exact Charge Accounting (`Proofs/NonconvexAndAccounting.lean`)

Formalizes Proposition 3.7, Appendix B.5, and Sections 4.1–4.3 of Bai and Ramdas (2026) [1]:

- `prop37_count_weighted_update_iff` & `prop37_sweep_budget_shrink_no_reopen`: Updating a single multiset entry $`A(D)`$ with multiplicity $`\nu + 1`$ preserves LOO validity if and only if $`(\nu+1)(\ell_{\mathrm{new}} - \ell_{\mathrm{old}}) \le \Delta_A(S)`$ (`NonconvexCountUpdateSpec`, Eq. 3.13), with no convexity required.
- `w5_discrete_grid_fixed_point_trap`: On the Appendix B.5 discrete grid $`\{1/10, 1/4, 2/5, 1/2, 1\}`$, $`R_{\mathrm{grid}}`$ stalls at fixed point $`(1/2, 2/5, 1/4)`$, whereas 1 pass of the Proposition 3.7 coordinate sweep reaches valid $`(1/2, 2/5, 1/10)`$, strictly beating the continuous $`R`$ lower bound $`1/5`$.
- `sec41_ebh_singleton_collapse`, `sec43_charge_accounting_identity`, & `sec43_expected_rejections_identities`: Proves for arbitrary $`K \in \mathbb{N}`$ that all $`2^K`$ subset inequalities collapse to $`K`$ singleton bounds for e-BH, that tail probabilities satisfy the exact charge accounting identity $`q_r = (r+1) c_{[r+1]}(p) + \sum_{j > r} c_{[j+1]}(p)`$ (`ChargeAccountingSpec`), and that $`\mathbb{E}[\kappa] = \sum_r q_r = \sum_r (2r+1) c_{[r+1]}(p) = S_1 + 2\sum_{s \ge 2} S_s`$.
- `w6_uebh_unused_slack`: On $`e = (4, 3, 2), \alpha = 1/10`$, `U-eBH` leaves strict unused slack ($`q_{U,1} = 1/5 < 3/10 = q^*_1`$).

### 2.5 Pillar 4 — Closed-Form `RU-eBH`, Greatest-Convex-Minorant `RC-eBH`, LP Duality & Random-$`T`$ Boundary (`Proofs/RandomizedEbh.lean`)

Formalizes Section 4 and Appendix C of Bai and Ramdas (2026) [1] for arbitrary $`K \in \mathbb{N}`$ with zero `Classical.choice` and zero `Quot.sound`:

- `lemC1_prop41_ruebh_valid_and_tails`, `prop41_ruebh_dominates_uebh`, & `prop41_ruebh_stochastically_largest`: Proves for arbitrary $`K > 0`$ that closed-form `RU-eBH` (Algorithm 2, Eq. 4.5) defines a valid boosting distribution in menu (4.4), uniformly dominates `U-eBH` (`RuebhOptimalSpec`), and is stochastically largest over all rules in menu (4.4) (Proposition 4.1).
- `lemC4_minorant_charges_nonneg_antitone`, `lemC6_slope_difference_bound`, & `prop42_rcebh_all_subsets_valid`: Proves for arbitrary $`K`$ that the greatest convex minorant $`S^\#`$ yields nonnegative non-increasing charges $`c^\#_r = S^\#_r - S^\#_{r+1}`$ satisfying the slope-difference bound $`(K-1-r)(c_r - c_{r'}) \le \alpha (e_r - e_{r'})`$ (Lemma C.6) and, via prefix-to-suffix exchange induction, **all $`2^K - 1`$ nonempty subset constraints** $`|T| \sum_{j \in T} c^\#_j \le \alpha \sum_{j \in T} e_j`$ (`RcebhSubsetValidSpec`, Eq. 4.7).
- `prop42_rcebh_dominates_ruebh`: Proves for arbitrary $`K > 0`$ that `RC-eBH` tails $`q^\#_r = (r+1) S^\#_r - r S^\#_{r+1}`$ (Eq. 4.8) uniformly dominate `RU-eBH` tails $`q^*_r`$.
- `prop42_rcebh_lp_duality_optimality`: Proves for arbitrary $`K, M`$ via pigeonhole suffix intersection (`subset_suffix_intersection_ge`) and finite-sum swapping that any LP-dual feasible $`(\lambda, \mu)`$ upper-bounds $`\mathbb{E}_Q[|R|]`$ over **every** finite-support randomized rule $`Q`$ certified by the closed e-BH e-collection (`RcebhLpDualOptSpec`).
- `w7_ruebh_strictly_dominates_uebh`, `w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap`, & `rem44_random_T_rcebh_fails_while_ruebh_holds`: Certifies strict dominance on `W7` ($`e=(5,3,1)`$) and `W8` ($`e=(8,4,2)`$: $`\mathbb{E}[\kappa^\#] = 41/30`$ vs. $`\mathbb{E}[\kappa^*] = 1`$, `+36.7%`, with exact zero-gap dual $`\lambda = (1, 3, 0), \mu = 0`$), and establishes an exact Remark 4.4 selective-inference random-$`T`$ counterexample ($`K=2, \alpha=1/4`$, two equiprobable states) where $`\mathbb{E}[E_j \mathbf{1}_{j \in T}] = 1 \le 1`$ for every $`j`$ and `RU-eBH` preserves $`\mathrm{FDR} = 1/4 \le \alpha`$, whereas $`\mathbb{E}[E^{\overline{\mathrm{eBH}}}_T] = 3/2 > 1`$ and `RC-eBH` breaches $`\mathrm{FDR} = 5/16 > 1/4 = \alpha`$.

### 2.6 Pillar 5 — Compositional Safety, Dual-TCB Dominance, Outward Interval Gate & 8 `BugCert` Disproofs

- `outwardLeGate_sound` & `checkAllUpperBounds_sound` (`ConstellationCore.CertComb`): Fail-closed 3-way outward IEEE-754 interval gate soundness and mutual exclusivity.
- `ec09_compositional_five_pillar_safety` & `ec10_dual_tcb_dominance` / `ec10_anti_goodhart_gaming_detected`: Compositional elimination of all 8 defect classes and formal proof that ex-vendor Dual-TCB dominates full-repo TCB.
- `pairwise_w1_to_w8_strictly_distinct` (`ConstellationCore.PairwiseWitness`) & `eclosure_wire_json_lf_hygiene` (`ConstellationCore.WireJson`).
- `BugInjection/{B01..B08,All}.lean` (`ConstellationCore.BugCert`): 8 independent machine-checked refutations separating clean certified algorithms from buggy counterparts (`B01` invalid e-value, `B02` conditional overspend, `B03` missing $`1/(n+1)`$ share, `B04` incomparable pointwise min, `B05` discrete-grid fixed-point trap, `B06` U-eBH slack, `B07` skipping convex minorant on raw $`\beta_s`$, `B08` applying RC-eBH to random $`T`$).

---

## 3. Exact Python Engine, 128/128 Golden Parity & Zero-Gap LP Dual Construction

`python/eclosure_engine.py` implements every Pillar 1–5 procedure strictly in Python stdlib (`fractions.Fraction` + `math.nextafter` outward float64 intervals, zero third-party packages). In particular, `rcebh_lp_dual_certificate` constructs exact rational dual multipliers $`(\lambda, \mu)`$ directly from the $`O(K)`$ lower convex hull vertices $`0 = v_0 < v_1 < \dots < v_m = K`$ via $`\gamma_0 = v_1`$ and $`\gamma_j = v_{j+1} - v_{j-1}`$ ($`1 \le j < m`$), routing $`\gamma_0`$ to $`\mu`$ when the cap $`\beta_0 = 1 < \alpha m_1`$ binds and to $`\lambda_0`$ otherwise. Analytically, for any $`v_t \le k \le v_{t+1}`$,
$$\sum_{s=0}^{k-1} \lambda_s (k - s) + \mu k - k^2 = (k - v_t)(v_{t+1} - k) \ge 0,$$
guaranteeing dual feasibility and **exact zero duality gap** (`0.0`) for every ordered nonnegative $`e`$ and $`\alpha > 0`$.

`python/verify_parity.py --strict` verifies all **128 / 128** Lean-emitted golden vectors across 8 balanced families (`1,751` exact rational comparisons, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `0.0` LP duality gap across all 32 `ebh_suite` vectors).

---

## 4. Red-Team Verification (`RT1`–`RT4`) & Live Read-Only Dual Channel-1 Connectome Audit

### 4.1 4-Class Red-Team Suite (`artifacts/redteam_receipt.json`, `4 / 4 PASS`)

- **`RT1` (CRC Iterative Improvement & Contraction):** Exact Table 1 verification over $`k \in \{0, 1, 2, 10, 100\}`$ confirms exact validity and geometric contraction gap $`(2/3)^k`$ down to $`2.46 \times 10^{-19}`$ at $`k = 100`$. On a 20-split synthetic hierarchical convex-loss benchmark ($`n = 20, \alpha = 0.20`$), mean thresholds decrease strictly from `0.9509` ($`k=0`$) $`\to`$ `0.9414` ($`k=1`$) $`\to`$ `0.8737` ($`k=10`$) $`\to`$ `0.7524` ($`k=100`$) while every split maintains risk $`\le \alpha`$ (`0.0392` $`\to`$ `0.1988`).
- **`RT2` (Nonconvexity, Discrete Grid Traps & Admissibility):** Reproduces `W5` ($`R_{\mathrm{grid}}`$ trapped at `(1/2, 2/5, 1/4)`, Prop. 3.7 sweep reaching valid `(1/2, 2/5, 1/10)` in 1 pass below the continuous bound `1/5`), `W4` (`HLL = 61/40 > 3/2`), and exact nonconvex binary step-loss sweep gating.
- **`RT3` (10,000 Paired Randomized e-BH Realizations):** Across `10,000` paired $`U \sim \mathrm{Unif}(0,1)`$ trials (`2,500` each under independence $`\rho=0`$, equicorrelated $`\rho=0.5`$, $`\rho=0.9`$, and adversarial all-or-nothing null spikes; $`K=8, \alpha=0.10`$), `R_eBH <= R_UeBH <= R_RUeBH <= R_RCeBH` holds on **`10,000 / 10,000` (`100.0%`)** realizations, all empirical FDRs remain $`\le \alpha`$, and `max_lp_duality_gap == 0.0` with `0` dual infeasibilities. Under $`\rho = 0.5`$, mean rejections climb from `0.0464` (`e-BH`) $`\to`$ `0.9704` (`U-eBH`) $`\to`$ `1.3084` (`RU-eBH`) $`\to`$ `1.6968` (`RC-eBH`).
- **`RT4` (Assumption-Violation Boundaries):** Confirms Remark 4.4 random-$`T`$ (`RU-eBH` $`1/4 \le \alpha`$ vs. `RC-eBH` $`5/16 > \alpha`$), `W1`–`W3`, non-exchangeability breach ($`9/10 > 1/2`$), and outward IEEE-754 interval gate interception of a $`10^{-17}`$ float64 boundary sign-flip mirage as `UNRESOLVED_NUMERICAL`.

### 4.2 Strictly Read-Only Dual Channel-1 Connectome Audit (`artifacts/channel1_eclosure_audit.json`)

Running `scripts/channel1_connectome_eclosure_audit.py --read-only` (`0` external writes, `0 B` GPU, verified via pre/post `stat()` checks and `TemporaryDirectory()` SQLite copy with `?mode=ro`):

1. **`ev_calibration.sqlite` CRC Bridge (`75` live resolved rows across `frontier_discovery: 9`, `harness2_plan: 39`, `radar: 20`, `reflex_ab: 7`, $`\alpha = 0.10`$):** Standard CRC yields threshold $`\lambda_{\mathrm{CRC}} = 31/40 = 0.775`$; Envelope CRC and Recertified CRC (`Alg. 1` + `Prop. 3.7` sweep) tighten to $`\lambda = 3/4 = 0.750`$ while maintaining exact LOO mean risk `0.092257 <= 0.100`.
2. **`reflex_ab_evidence.json` e-BH Bridge (`K = 9` live sequential e-values, $`\alpha = 0.05`$):** Expected rejections strictly increase across every layer of the hierarchy—`e-BH: 6.000000` $`\to`$ `U-eBH: 6.019159` $`\to`$ `RU-eBH: 6.020517` $`\to`$ `RC-eBH: 6.062370`—with lower-hull vertices `[0, 6, 9]`, dual feasibility `true`, and `lp_duality_gap == 0.0`.

---

## 5. Limitations & Scope Boundaries

1. **Finite-Support Rational Formalization & Abstract Minorant Scope:** Lean proofs in `EClosureCert` operate over exact rational expectations (`RatQ`, `FinDist m`) and finite-type multisets without invoking Mathlib measure theory; measurable selection on continuous standard Borel spaces (Proposition A.1 of Bai and Ramdas [1]) is outside Pure-`Init` scope. Furthermore, the universal Pillar 4 theorems (`prop42_rcebh_all_subsets_valid`, `prop42_rcebh_dominates_ruebh`, and `prop42_rcebh_lp_duality_optimality`) are proved over the abstract `IsGreatestConvexMinorant` and `LpDualCert` specifications for arbitrary $`K`$, while the executable Lean lower-hull routine `rcebhMinorant` (which uses `st.length` structural recursion fuel, $`O(K^2)`$ worst-case, vs. Python's $`O(K)`$ stack loop) is verified across all 128 golden vectors and concrete witnesses (`W7`, `W8`, `B07`).
2. **Discrete vs. Continuous Operators & Synthetic/Bridge Scope:** As proven in `W5` (`B05_DiscreteGridTrap`), discrete-grid fixed points of $`R_{\mathrm{grid}}`$ need not be admissible; Proposition 3.7 coordinate sweeps are required on finite grids. In `RT1`, the 20-split synthetic hierarchical benchmark evaluates the exact analytic geometric contraction iterate $`\lambda_k = a_{\mathrm{opt}} + \rho^k (a_{\mathrm{env}} - a_{\mathrm{opt}})`$ alongside exact Table 1 `two_type_iter` verification, and the Channel-1 `ev_calibration.sqlite` bridge audits single-threshold LOO slack over live calibration residuals rather than full multiset-indexed controllers.
3. **Random Null Set Selective Inference:** Remark 4.4 of Bai and Ramdas [1] observes that `RU-eBH`'s validity argument extends to random true-null sets $`T`$ under $`\mathbb{E}[E_j \mathbf{1}_{j \in T}] \le 1`$, whereas the `RC-eBH` mean-e-collection argument does not; our formal counterexample `rem44_random_T_rcebh_fails_while_ruebh_holds` (`B08_RandomTRcebhTrap`) concretely demonstrates a two-state random-$`T`$ regime where `RC-eBH` breaches FDR (`5/16 > 1/4`) while `RU-eBH` preserves `FDR <= alpha` (`1/4 <= 1/4`).

---

## 6. Attribution & Non-Affiliation

Independent personal research by **Jordan D. Endres** (ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)) with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, red-team suites, and kernel audits were independently machine-verified. Not affiliated with, endorsed by, or sponsored by Tian Bai, Aaditya Ramdas, Carnegie Mellon University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## References

1. Bai, T., & Ramdas, A. (2026). A uniform improvement to conformal risk control via a generalization of e-closure. *arXiv preprint arXiv:2610.35821*. https://doi.org/10.48550/arXiv.2610.35821
2. Angelopoulos, A. N., Bates, S., Fisch, A., Lei, L., & Schuster, T. (2024). Conformal Risk Control. *International Conference on Learning Representations (ICLR 2024)*; arXiv:2208.02814. https://doi.org/10.48550/arXiv.2208.02814
3. Wang, R., & Ramdas, A. (2022). False discovery rate control with e-values. *Journal of the Royal Statistical Society Series B: Statistical Methodology*, 84(3), 822–852. https://doi.org/10.1111/rssb.12489
4. Xu, Z., & Ramdas, A. (2023). More powerful multiple testing under dependence via randomization. *arXiv preprint arXiv:2305.11126*. https://doi.org/10.48550/arXiv.2305.11126
5. Xu, Z., Solari, A., Fischer, L., de Heide, R., Ramdas, A., & Goeman, J. (2025). Bringing closure to false discovery rate control: A general principle for multiple testing. *arXiv preprint arXiv:2509.02517*. https://doi.org/10.48550/arXiv.2509.02517
6. Vovk, V., & Wang, R. (2021). E-values: Calibration, combination, and applications. *The Annals of Statistics*, 49(3), 1736–1754. https://doi.org/10.1214/20-AOS2020
7. Benjamini, Y., & Hochberg, Y. (1995). Controlling the false discovery rate: A practical and powerful approach to multiple testing. *Journal of the Royal Statistical Society: Series B (Methodological)*, 57(1), 289–300. https://doi.org/10.1111/j.2517-6161.1995.tb02031.x
