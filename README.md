<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="EClosureCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Generalized e-Closure, Conformal Risk Control Recertification, and Randomized e-BH (arXiv:2610.35821)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core v1.6.0`](https://doi.org/10.5281/zenodo.25638756) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# EClosureCert: Pure-`Init` Lean `4.37.0` Verification of Generalized e-Closure, Recertified Conformal Risk Control & Randomized e-BH (`arXiv:2610.35821`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.6.0](https://img.shields.io/badge/ConstellationCore-v1.6.0%20(6%2F12%20Pillars)-0D7A44)](artifacts/constellation_core_pin.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.5412%25-C5221F)](docs/TRUSTED_BASE.md)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25641149.svg)](https://doi.org/10.5281/zenodo.25641149)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and stdlib-only Python exact-rational / outward-interval reference engine for **Tian Bai and Aaditya Ramdas ([`arXiv:2610.35821`](https://arxiv.org/abs/2610.35821))**, *"A uniform improvement to conformal risk control via a generalization of e-closure"*.

Consumes verbatim vendored **`ConstellationCore v1.6.0`** (DOI [`10.5281/zenodo.25638756`](https://doi.org/10.5281/zenodo.25638756)) across **`6 / 12` pillars** (`RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `39` canon refs, `0` duplicate candidates, `PIN_VERIFIED`) to certify all five pillars (`P1`–`P5`), `8 / 8` `BugCert` assumption-violation disproofs (`B01`–`B08`), `8 / 8` lowercase failing negative controls (`lean/neg/neg_01..08.lean`), `128 / 128` Lean-emitted balanced golden vectors (`r = 1.0`, `0.0` drift), `4 / 4` red-team suites (`RT1`–`RT4`), and a strictly read-only dual Channel-1 Connectome bridge (`ev_calibration.sqlite` + `reflex_ab_evidence.json`).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **86 / 86** Lake jobs (`26` positive modules: `25` project + `1` vendored `ConstellationCore v1.6.0`), **198** audited project public theorems (`38 []`, `160 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **296** canon = **494** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` & Comparator** | **42** anonymous headline `example`s, **42** `#guard_msgs` pins (`6 []`, `36 [propext]`), exact LF `file_sha256` lock across `29` Lean & Lake files (`lake_dir = "lean"`, `enable_nanoda = true`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **128 / 128** balanced exact-rational vectors (`8` families × `16`, `1,751` exact scalar comparisons) emitted via `ConstellationCore.WireJson`, verified 1:1 against stdlib-only `python/eclosure_engine.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `0.0` LP duality gap) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/eclosure_engine.py`](python/eclosure_engine.py) |
| **4-Class Red-Team & Dual Channel-1 Bridge** | **4 / 4** red-team classes (`RT1`–`RT4`: `10,000` paired $`U \sim \mathrm{Unif}(0,1)`$ trials, `0` dominance violations, `0.0` LP duality gap); live read-only Channel-1 audit (`75` resolved `ev_calibration.sqlite` rows: CRC `0.775` $\to$ Recertified `0.750`; `K=9` `reflex_ab_evidence.json`: `e-BH 6.000` $\to$ `U-eBH 6.019` $\to$ `RU-eBH 6.021` $\to$ `RC-eBH 6.062`, `0.0` LP gap, `0` external writes, `0 B` GPU) | [`artifacts/redteam_receipt.json`](artifacts/redteam_receipt.json) · [`artifacts/channel1_eclosure_audit.json`](artifacts/channel1_eclosure_audit.json) |
| **Anti-Goodhart Dual TCB (`36` Code Files)** | **Tier-1:** `47` LOC (**`0.5412%`** `<= 5.00%` of `8,684` project LOC) · **Tier-2:** `1,101` LOC · **Proofs:** `4,916` LOC · **Safe Host:** `2,620` LOC · **Vendor (`4,492` LOC):** excluded (`13,176` full-repo, `0.3567%`, `0`-LOC delta vs. `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls, BugCerts & Tests** | **8 / 8** `BugCert` disproofs (`B01`–`B08`); **8 / 8** lowercase `lean/neg/neg_01..08.lean` genuine kernel refutations (`rc = 1`); **8 / 8** `trust_audit` self-tests; **13 / 13** pytest; `0` `ruff` / `ty` diagnostics; `rc reuse-audit` `PIN_VERIFIED` (`39` refs, `0` duplicates) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/EClosureCert/`)

| Pillar | Lean Module | Certified Theorems & Sharpness Witnesses (`arXiv:2610.35821`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/EClosureCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`47` LOC, `0.5412%`, `0` orphaned): `ValidEValSpec`, `CertifiedActionSpec`, `EClosureLawsSpec`, `CondRecertSpec`, `LooCrcValidSpec`, `ConvexContractionRateSpec`, `NonconvexCountUpdateSpec`, `ChargeAccountingSpec`, `RuebhOptimalSpec`, `RcebhSubsetValidSpec`, `RcebhLpDualOptSpec`, `DualTcbDominanceSpec` | Spec (`0`) |
| **Core** | [`Core.lean`](lean/EClosureCert/Core.lean) | Exact `RatQ` ordered-field algebra, `ecDivRaw`, `ecMin`/`ecMax`, `ecPowQ`, `sumFinRatQ` ring/swap lemmas, and `RatInterval` containment | `96` (`8` / `88`) |
| **P1** | [`Proofs/GeneralizedEClosure.lean`](lean/EClosureCert/Proofs/GeneralizedEClosure.lean) | **Thm. 2.1 (Eqs. 2.1–2.7):** certified selection/envelope risk control, canonical e-value equivalence, extensive/monotone/idempotent closure laws, fixed point $`M = C_\alpha(E^M)`$; **Prop. 2.2 (Eqs. 2.8–2.9):** conditional recertification; **W1/W2** disproof witnesses | `14` (`2` / `12`) |
| **P2** | [`Proofs/CrcRecertification.lean`](lean/EClosureCert/Proofs/CrcRecertification.lean) | **Lem. 3.1 / Thm. 3.2 (Eqs. 3.5–3.8):** LOO validity iff, equal-share budgets sum to $`(n+1)\alpha`$, monotone chain; **Lem. B.2 / Thm. 3.5 / Prop. 3.6 (Eqs. 3.9–3.12):** convex contraction rate $`\rho = n/(n+1)`$, fixed-point iff admissibility, exact Table 1 two-type recurrence & limit admissibility; **W3/W4** traps | `15` (`2` / `13`) |
| **P3** | [`Proofs/NonconvexAndAccounting.lean`](lean/EClosureCert/Proofs/NonconvexAndAccounting.lean) | **Prop. 3.7 (Eq. 3.13):** count-weighted nonconvex update iff & sweep budget shrinkage; **App. B.5 (W5):** discrete-grid fixed-point trap vs. 1-pass sweep; **Secs. 4.1–4.3:** e-BH singleton collapse, arbitrary-$`K`$ charge accounting & $`\mathbb{E}[\kappa]`$ identities, **W6** U-eBH slack | `7` (`1` / `6`) |
| **P4** | [`Proofs/RandomizedEbh.lean`](lean/EClosureCert/Proofs/RandomizedEbh.lean) | **Lem. C.1 / Prop. 4.1 (Alg. 2, Eq. 4.5):** closed-form RU-eBH validity, dominance over U-eBH, stochastic maximality; **Lem. C.4–C.6 / Prop. 4.2 (Eqs. 4.6–4.8):** $`O(K)`$ greatest convex minorant $`S^\#`$, arbitrary-$`K`$ validity across all $`2^K-1`$ subsets, dominance over RU-eBH, arbitrary-$`(K,M)`$ LP-duality optimality, **W7/W8** (`0` LP gap), and **Rem. 4.4** random-$`T`$ boundary (`RU-eBH 1/4 <= alpha` vs. `RC-eBH 5/16 > alpha`) | `20` (`0` / `20`) |
| **P5** | [`Proofs/CompositionalSafety.lean`](lean/EClosureCert/Proofs/CompositionalSafety.lean) + [`BugInjection/All.lean`](lean/EClosureCert/BugInjection/All.lean) | Outward IEEE-754 interval gate soundness, `CertComb.checkAllZip`, **EC09** compositional 5-pillar safety, **EC10** Dual-TCB anti-Goodhart dominance, `PairwiseWitness` W1–W8 separation, `WireJson` LF hygiene, and **8 / 8** `BugCert` disproofs (`B01`–`B08`) | `44` (`24` / `20`) |
| **Root** | [`EClosureCert.lean`](lean/EClosureCert.lean) | `WireJson` LF-hygiene re-export & unified 5-pillar + 8-BugCert capstone `eclosurecert_frontier_complete_pack` | `2` (`1` / `1`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (`eclosurecert-frontier/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B python/redteam_suite.py --strict
python -B scripts/channel1_connectome_eclosure_audit.py --read-only
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/ tests/
ty check
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, `BugCert` disproofs, Python golden-vector parity checks, and independent kernel checks were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Tian Bai, Aaditya Ramdas, Carnegie Mellon University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
