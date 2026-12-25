"""4-class adversarial red-team test suite (RT1-RT4) for EClosureCert-Frontier."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.redteam_suite import (  # noqa: E402
    run_rt1_crc_contraction,
    run_rt2_nonconvex_and_grid_traps,
    run_rt3_randomized_ebh_dominance,
    run_rt4_assumption_violation_boundaries,
)


def test_rt1_crc_contraction_and_synthetic_benchmark() -> None:
    res = run_rt1_crc_contraction()
    assert res["passed"] is True
    assert res["all_risks_valid"] is True
    assert res["strict_lambda_reduction"] is True
    assert all(row["valid"] and row["contract_ok"] for row in res["table1_checks"])


def test_rt2_nonconvex_discrete_grid_and_incomparable_min() -> None:
    res = run_rt2_nonconvex_and_grid_traps()
    assert res["passed"] is True
    assert res["w5_trapped"] is True
    assert res["w5_sweep_escapes_below_continuous_1_5"] is True
    assert res["w4_pointwise_min_invalid"] is True
    assert res["w4_pointwise_min_HLL"] == [61, 40]
    assert res["nonconvex_step_sweep_verified"] is True


def test_rt3_randomized_ebh_10k_dominance_and_zero_lp_gap() -> None:
    res = run_rt3_randomized_ebh_dominance()
    assert res["passed"] is True
    assert res["total_paired_trials"] == 10000
    assert res["realization_dominance_violations"] == 0
    assert res["realization_dominance_rate"] == 1.0
    assert res["dual_infeasible_count"] == 0
    assert res["max_lp_duality_gap"] == 0.0


def test_rt4_assumption_violation_boundaries() -> None:
    res = run_rt4_assumption_violation_boundaries()
    assert res["passed"] is True
    assert res["rem44_random_T_trap_verified"] is True
    assert res["rem44_fdr_ruebh"] == [1, 4]
    assert res["rem44_fdr_rcebh"] == [5, 16]
    assert res["w1_invalid_evalue_verified"] is True
    assert res["w2_cond_overspend_verified"] is True
    assert res["w3_missing_share_verified"] is True
    assert res["non_exchangeability_breach_verified"] is True
    assert res["float64_boundary_mirage_caught"] is True
    assert res["float64_gate_verdict"] == "UNRESOLVED_NUMERICAL"
