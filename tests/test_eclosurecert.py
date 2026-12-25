"""Core engine, golden-vector parity, Channel-1 audit, and Dual-TCB tests for EClosureCert."""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.eclosure_engine import (  # noqa: E402
    APP_B5_GRID,
    OutwardInterval,
    TwoTypeCtrl,
    charge_accounting,
    check_cond_recert,
    check_eclosure_menu,
    crc_loo_step,
    ebh_count,
    outward_le_gate,
    prop37_count_update,
    rcebh_lp_dual_certificate,
    rcebh_minorant,
    rem44_random_t_eval,
    ruebh_pk,
    ruebh_tails,
    two_type_grid_prop37_sweep,
    two_type_grid_r_step,
    two_type_iter,
    two_type_r_step,
    two_type_valid,
    uebh_tails,
)
from python.verify_parity import run_parity  # noqa: E402
from scripts.channel1_connectome_eclosure_audit import run_channel1_audit  # noqa: E402
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402


def test_pillar1_eclosure_and_cond_recert() -> None:
    valid = check_eclosure_menu(
        Fraction(1, 10),
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1), Fraction(1)],
        [Fraction(1, 10), Fraction(1, 10)],
    )
    assert valid.e_valid and valid.action_certified and valid.risk_controlled

    w1 = check_eclosure_menu(
        Fraction(1, 10),
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(3), Fraction(0)],
        [Fraction(7, 32), Fraction(0)],
    )
    assert (not w1.e_valid) and w1.action_certified and (not w1.risk_controlled)

    w2 = check_cond_recert(
        Fraction(1, 5),
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0)],
        [Fraction(1, 5), Fraction(1, 5)],
        [Fraction(2), Fraction(0)],
    )
    assert (not w2.assumptions_ok) and (not w2.risk_controlled)


def test_pillar2_crc_loo_and_two_type_table1() -> None:
    w3 = crc_loo_step(
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(5, 8), Fraction(5, 8), Fraction(5, 8)],
        Fraction(1, 2),
    )
    assert w3.base_valid and (not w3.step_feasible) and (not w3.new_valid)

    k1 = two_type_iter(1)
    assert k1 == TwoTypeCtrl(Fraction(1, 2), Fraction(23, 60), Fraction(1, 5))
    k2 = two_type_iter(2)
    assert k2 == TwoTypeCtrl(Fraction(1, 2), Fraction(17, 45), Fraction(31, 180))
    assert two_type_valid(k1) and two_type_valid(k2)

    # Full 6-constraint parity with Lean twoTypeRecertStep off the Table-1 trajectory
    alt_adm = TwoTypeCtrl(Fraction(1, 2), Fraction(2, 5), Fraction(1, 10))
    assert two_type_r_step(alt_adm) == alt_adm
    assert two_type_valid(two_type_r_step(alt_adm))
    crc_init = TwoTypeCtrl(Fraction(3, 4), Fraction(2, 3), Fraction(1, 2))
    crc_step = two_type_r_step(crc_init)
    assert crc_step == TwoTypeCtrl(Fraction(1, 2), Fraction(31, 72), Fraction(5, 18))
    assert two_type_valid(crc_step)


def test_pillar3_prop37_grid_sweep_and_accounting() -> None:
    env = TwoTypeCtrl(Fraction(1, 2), Fraction(2, 5), Fraction(1, 4))
    assert two_type_grid_r_step(env, APP_B5_GRID) == env
    # Regression: HL uses weight 1/2 in HLL, matching Lean twoTypeGridRStep
    off_grid = TwoTypeCtrl(Fraction(1, 2), Fraction(3, 5), Fraction(1, 10))
    assert two_type_grid_r_step(off_grid, APP_B5_GRID) == TwoTypeCtrl(
        Fraction(1, 2), Fraction(1, 2), Fraction(1, 10)
    )
    sw = two_type_grid_prop37_sweep(env, APP_B5_GRID)
    assert sw == TwoTypeCtrl(Fraction(1, 2), Fraction(2, 5), Fraction(1, 10))
    assert two_type_valid(sw)

    upd = prop37_count_update(2, 1, Fraction(1), Fraction(9, 10), Fraction(3, 4), Fraction(1, 2))
    assert upd.feasible and upd.cost == Fraction(3, 10) and upd.delta == Fraction(1, 2)

    acc = charge_accounting([Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)])
    assert acc.exp_rej == acc.sum_tails == acc.sum_odd_charges == acc.sum_weighted_cum


def test_pillar4_ruebh_rcebh_w7_w8_and_rem44() -> None:
    w7_e = [Fraction(5), Fraction(3), Fraction(1)]
    q_u = uebh_tails(Fraction(1, 10), w7_e)
    q_ru = ruebh_tails(Fraction(1, 10), w7_e)
    assert q_u == (Fraction(1, 5), Fraction(1, 5), Fraction(1, 10))
    assert q_ru == (Fraction(3, 10), Fraction(7, 30), Fraction(1, 10))
    assert ebh_count(Fraction(1, 10), w7_e) == 0

    w8_e = [Fraction(8), Fraction(4), Fraction(2)]
    rc = rcebh_minorant(Fraction(1, 10), w8_e)
    assert rc.tails == (Fraction(7, 15), Fraction(9, 20), Fraction(9, 20))
    assert rc.exp_rej == Fraction(41, 30)
    dual = rcebh_lp_dual_certificate(Fraction(1, 10), w8_e)
    assert dual.dual_feasible and dual.duality_gap == Fraction(0)
    assert dual.lam == (Fraction(1), Fraction(3), Fraction(0)) and dual.mu == Fraction(0)

    pk_ru = ruebh_pk(Fraction(1, 10), w8_e)
    assert sum(pk_ru, Fraction(0)) == Fraction(7, 15)

    r44 = rem44_random_t_eval(
        Fraction(1, 4), Fraction(1, 2), [Fraction(4), Fraction(2)], [Fraction(2), Fraction(0)]
    )
    assert r44["fdr_ruebh"] == Fraction(1, 4) and r44["ruebh_valid"] is True
    assert r44["fdr_rcebh"] == Fraction(5, 16) and r44["rcebh_valid"] is False


def test_pillar5_outward_interval_gate() -> None:
    exact_lhs = Fraction(1, 10) + Fraction(1, 10**17)
    exact_rhs = Fraction(1, 10)
    iv_l = OutwardInterval.from_fraction(exact_lhs)
    iv_r = OutwardInterval.from_fraction(exact_rhs)
    assert iv_l.contains_exact(exact_lhs) and iv_r.contains_exact(exact_rhs)
    assert outward_le_gate(iv_l.lo, iv_l.hi, iv_r.lo, iv_r.hi) == "UNRESOLVED_NUMERICAL"
    assert outward_le_gate(Fraction(1, 10), Fraction(1, 10), Fraction(1, 5), Fraction(1, 5)) == "CERTIFIED_VALID"
    assert outward_le_gate(Fraction(1, 5), Fraction(1, 4), Fraction(1, 10), Fraction(1, 8)) == "CERTIFIED_INVALID"


def test_golden_vectors_128_exact_parity() -> None:
    gv_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    receipt = run_parity(gv_path, receipt_path=None)
    assert receipt["status"] == "PASS"
    assert receipt["total_vectors"] == 128
    assert receipt["passed_vectors"] == 128
    assert receipt["agreement_rate"] == 1.0
    assert receipt["pearson_r"] == 1.0
    assert receipt["max_abs_drift"] == 0.0


def test_channel1_fallback_audit_readonly() -> None:
    rep = run_channel1_audit(fallback_only=True, write_path=None)
    assert rep["ok"] is True
    assert rep["read_only_enforced"] is True
    assert rep["external_writes"] == 0
    assert rep["gpu_vram_mib"] == 0
    assert rep["crc_calibration_bridge"]["dominance_chain_verified"] is True
    assert rep["crc_calibration_bridge"]["all_loo_risks_valid"] is True
    assert rep["reflex_ebh_bridge"]["lp_zero_gap_verified"] is True
    assert rep["reflex_ebh_bridge"]["lp_duality_gap"] == 0.0


def test_dual_tcb_and_self_tests() -> None:
    st = run_hard_negative_self_tests()
    assert st["ok"] is True and st["passed_cases"] == 8
    tcb = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert tcb["passed"] is True
    assert tcb["anti_goodhart_vendor_excluded"] is True
    assert tcb["lean_holes_count"] == 0
    assert tcb["python_violations_count"] == 0
    assert tcb["strata_4_project_owned"]["tier1_ratio"] <= 0.05


def test_vendor_pin_immutable_v160() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["version"] == "1.6.0"
    assert pin["sha256"] == "aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1"
    assert pin["zenodo_doi"] == "10.5281/zenodo.25638756"
