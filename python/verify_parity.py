"""Exact 128/128 Lean-to-Python golden-vector parity verifier for EClosureCert-Frontier."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import sys
from fractions import Fraction
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.eclosure_engine import (  # noqa: E402
    TwoTypeCtrl,
    charge_accounting,
    check_cond_recert,
    check_eclosure_menu,
    crc_loo_step,
    ebh_count,
    frac_to_pair,
    outward_le_gate,
    prop37_count_update,
    rcebh_lp_dual_certificate,
    rcebh_minorant,
    rem44_random_t_eval,
    ruebh_pk,
    ruebh_tails,
    to_fraction,
    two_type_constraints,
    two_type_grid_prop37_sweep,
    two_type_grid_r_step,
    two_type_iter,
    two_type_valid,
    uebh_tails,
)


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2 or xs == ys:
        return 1.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 and dy == 0.0:
        return 1.0
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def _check_frac(
    label: str,
    lean_pair: list[int],
    py_val: Fraction,
    lean_floats: list[float],
    py_floats: list[float],
    drifts: list[float],
    mismatches: list[str],
) -> None:
    lean_f = to_fraction(lean_pair)
    lean_floats.append(float(lean_f))
    py_floats.append(float(py_val))
    drift = abs(float(lean_f - py_val))
    drifts.append(drift)
    if lean_f != py_val or frac_to_pair(py_val) != lean_pair:
        mismatches.append(f"{label}: lean={lean_pair} py={frac_to_pair(py_val)}")


def verify_vector(
    vec: dict[str, Any],
    lean_floats: list[float],
    py_floats: list[float],
    drifts: list[float],
) -> tuple[bool, list[str]]:
    """Verify one Lean golden vector against exact Python reference engine."""
    mismatches: list[str] = []
    vid = str(vec["id"])
    kind = str(vec["kind"])

    if kind == "eclosure_menu":
        res = check_eclosure_menu(
            to_fraction(vec["alpha"]),
            [to_fraction(x) for x in vec["probs"]],
            [to_fraction(x) for x in vec["e_vals"]],
            [to_fraction(x) for x in vec["losses"]],
        )
        _check_frac(f"{vid}.exp_e", vec["exp_e"], res.exp_e, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.exp_loss", vec["exp_loss"], res.exp_loss, lean_floats, py_floats, drifts, mismatches)
        if res.e_valid != bool(vec["e_valid"]):
            mismatches.append(f"{vid}.e_valid: lean={vec['e_valid']} py={res.e_valid}")
        if res.action_certified != bool(vec["action_certified"]):
            mismatches.append(f"{vid}.action_certified")
        if res.risk_controlled != bool(vec["risk_controlled"]):
            mismatches.append(f"{vid}.risk_controlled")

    elif kind == "cond_recert":
        res = check_cond_recert(
            to_fraction(vec["alpha"]),
            [to_fraction(x) for x in vec["probs"]],
            [to_fraction(x) for x in vec["g_cond"]],
            [to_fraction(x) for x in vec["h_bound"]],
            [to_fraction(x) for x in vec["b_bound"]],
            [to_fraction(x) for x in vec["w_cond"]],
        )
        _check_frac(f"{vid}.exp_g_plus_w", vec["exp_g_plus_w"], res.exp_g_plus_w, lean_floats, py_floats, drifts, mismatches)
        if res.assumptions_ok != bool(vec["assumptions_ok"]):
            mismatches.append(f"{vid}.assumptions_ok")
        if res.risk_controlled != bool(vec["risk_controlled"]):
            mismatches.append(f"{vid}.risk_controlled")

    elif kind == "crc_loo_step":
        res = crc_loo_step(
            [to_fraction(x) for x in vec["r_base"]],
            [to_fraction(x) for x in vec["r_new"]],
            to_fraction(vec["alpha"]),
        )
        _check_frac(f"{vid}.total_base", vec["total_base"], res.total_base, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.total_new", vec["total_new"], res.total_new, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.budget_cap", vec["budget_cap"], res.budget_cap, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.unused_budget", vec["unused_budget"], res.unused_budget, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.equal_share", vec["equal_share"], res.equal_share, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["equal_budgets"], res.equal_budgets, strict=True)):
            _check_frac(f"{vid}.equal_budgets[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        if res.base_valid != bool(vec["base_valid"]):
            mismatches.append(f"{vid}.base_valid")
        if res.step_feasible != bool(vec["step_feasible"]):
            mismatches.append(f"{vid}.step_feasible")
        if res.new_valid != bool(vec["new_valid"]):
            mismatches.append(f"{vid}.new_valid")

    elif kind == "two_type_ctrl":
        ctrl = TwoTypeCtrl(
            to_fraction(vec["a_HH"]),
            to_fraction(vec["a_HL"]),
            to_fraction(vec["a_LL"]),
        )
        if bool(vec["is_iter"]):
            k_val = int(vec["k"])
            it = two_type_iter(k_val)
            _check_frac(f"{vid}.a_HH", vec["a_HH"], it.a_hh, lean_floats, py_floats, drifts, mismatches)
            _check_frac(f"{vid}.a_HL", vec["a_HL"], it.a_hl, lean_floats, py_floats, drifts, mismatches)
            _check_frac(f"{vid}.a_LL", vec["a_LL"], it.a_ll, lean_floats, py_floats, drifts, mismatches)
            _check_frac(f"{vid}.rho_pow_k", vec["rho_pow_k"], Fraction(2, 3) ** k_val, lean_floats, py_floats, drifts, mismatches)
        c = two_type_constraints(ctrl)
        for cname in ("c_HHH", "c_HHL", "c_HLL", "c_LLL"):
            _check_frac(f"{vid}.{cname}", vec[cname], c[cname], lean_floats, py_floats, drifts, mismatches)
        if two_type_valid(ctrl) != bool(vec["valid"]):
            mismatches.append(f"{vid}.valid")

    elif kind == "prop37_update":
        res = prop37_count_update(
            int(vec["n"]),
            int(vec["nu"]),
            to_fraction(vec["t_old"]),
            to_fraction(vec["l_new"]),
            to_fraction(vec["l_old"]),
            to_fraction(vec["alpha"]),
        )
        _check_frac(f"{vid}.delta", vec["delta"], res.delta, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.cost", vec["cost"], res.cost, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.t_new", vec["t_new"], res.t_new, lean_floats, py_floats, drifts, mismatches)
        if res.feasible != bool(vec["feasible"]):
            mismatches.append(f"{vid}.feasible")

    elif kind == "two_type_grid_sweep":
        grid = [to_fraction(x) for x in vec["grid"]]
        st = [to_fraction(x) for x in vec["start"]]
        c0 = TwoTypeCtrl(st[0], st[1], st[2])
        rg = two_type_grid_r_step(c0, grid)
        sw = two_type_grid_prop37_sweep(c0, grid)
        for i, pv in enumerate((rg.a_hh, rg.a_hl, rg.a_ll)):
            _check_frac(f"{vid}.r_grid[{i}]", vec["r_grid"][i], pv, lean_floats, py_floats, drifts, mismatches)
        for i, pv in enumerate((sw.a_hh, sw.a_hl, sw.a_ll)):
            _check_frac(f"{vid}.prop37_sweep[{i}]", vec["prop37_sweep"][i], pv, lean_floats, py_floats, drifts, mismatches)
        if two_type_valid(rg) != bool(vec["r_grid_valid"]):
            mismatches.append(f"{vid}.r_grid_valid")
        if two_type_valid(sw) != bool(vec["sweep_valid"]):
            mismatches.append(f"{vid}.sweep_valid")

    elif kind == "charge_accounting":
        pk = [to_fraction(x) for x in vec["pk"]]
        res = charge_accounting(pk)
        for i, (lp, pv) in enumerate(zip(vec["tails"], res.tails, strict=True)):
            _check_frac(f"{vid}.tails[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["charges"], res.charges, strict=True)):
            _check_frac(f"{vid}.charges[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["cum_charges"], res.cum_charges, strict=True)):
            _check_frac(f"{vid}.cum_charges[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.exp_rej", vec["exp_rej"], res.exp_rej, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.sum_tails", vec["sum_tails"], res.sum_tails, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.sum_odd_charges", vec["sum_odd_charges"], res.sum_odd_charges, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.sum_weighted_cum", vec["sum_weighted_cum"], res.sum_weighted_cum, lean_floats, py_floats, drifts, mismatches)

    elif kind == "ebh_suite":
        alpha = to_fraction(vec["alpha"])
        e_ord = [to_fraction(x) for x in vec["e_ord"]]
        py_ebh = ebh_count(alpha, e_ord)
        if py_ebh != int(vec["ebh_count"]):
            mismatches.append(f"{vid}.ebh_count: lean={vec['ebh_count']} py={py_ebh}")
        q_u = uebh_tails(alpha, e_ord)
        q_ru = ruebh_tails(alpha, e_ord)
        pk_ru = ruebh_pk(alpha, e_ord)
        c_ru = charge_accounting(pk_ru).charges
        rc = rcebh_minorant(alpha, e_ord)
        dual = rcebh_lp_dual_certificate(alpha, e_ord)

        for i, (lp, pv) in enumerate(zip(vec["uebh_tails"], q_u, strict=True)):
            _check_frac(f"{vid}.uebh_tails[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["ruebh_tails"], q_ru, strict=True)):
            _check_frac(f"{vid}.ruebh_tails[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["ruebh_pk"], pk_ru, strict=True)):
            _check_frac(f"{vid}.ruebh_pk[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["ruebh_charges"], c_ru, strict=True)):
            _check_frac(f"{vid}.ruebh_charges[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["rcebh_minorant"], rc.minorant, strict=True)):
            _check_frac(f"{vid}.rcebh_minorant[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        if list(rc.hull_vertices) != list(vec["rcebh_hull_vertices"]):
            mismatches.append(f"{vid}.rcebh_hull_vertices: lean={vec['rcebh_hull_vertices']} py={list(rc.hull_vertices)}")
        for i, (lp, pv) in enumerate(zip(vec["rcebh_charges"], rc.charges, strict=True)):
            _check_frac(f"{vid}.rcebh_charges[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        for i, (lp, pv) in enumerate(zip(vec["rcebh_tails"], rc.tails, strict=True)):
            _check_frac(f"{vid}.rcebh_tails[{i}]", lp, pv, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.exp_rej_uebh", vec["exp_rej_uebh"], sum(q_u, Fraction(0)), lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.exp_rej_ruebh", vec["exp_rej_ruebh"], sum(q_ru, Fraction(0)), lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.exp_rej_rcebh", vec["exp_rej_rcebh"], rc.exp_rej, lean_floats, py_floats, drifts, mismatches)
        if not dual.dual_feasible or dual.duality_gap != Fraction(0):
            mismatches.append(f"{vid}.lp_dual: feasible={dual.dual_feasible} gap={dual.duality_gap}")

    elif kind == "rem44_random_T":
        res = rem44_random_t_eval(
            to_fraction(vec["alpha"]),
            to_fraction(vec["p_state0"]),
            [to_fraction(x) for x in vec["e_state0"]],
            [to_fraction(x) for x in vec["e_state1"]],
        )
        fdr_ru = res["fdr_ruebh"]
        fdr_rc = res["fdr_rcebh"]
        assert isinstance(fdr_ru, Fraction) and isinstance(fdr_rc, Fraction)
        _check_frac(f"{vid}.fdr_ruebh", vec["fdr_ruebh"], fdr_ru, lean_floats, py_floats, drifts, mismatches)
        _check_frac(f"{vid}.fdr_rcebh", vec["fdr_rcebh"], fdr_rc, lean_floats, py_floats, drifts, mismatches)
        if bool(res["ruebh_valid"]) != bool(vec["ruebh_valid"]):
            mismatches.append(f"{vid}.ruebh_valid")
        if bool(res["rcebh_valid"]) != bool(vec["rcebh_valid"]):
            mismatches.append(f"{vid}.rcebh_valid")

    elif kind == "outward_interval_gate":
        verdict = outward_le_gate(
            to_fraction(vec["lhs_lo"]),
            to_fraction(vec["lhs_hi"]),
            to_fraction(vec["rhs_lo"]),
            to_fraction(vec["rhs_hi"]),
        )
        if verdict != str(vec["verdict"]):
            mismatches.append(f"{vid}.verdict: lean={vec['verdict']} py={verdict}")
        lean_floats.append(1.0 if verdict == "CERTIFIED_VALID" else 0.0)
        py_floats.append(1.0 if str(vec["verdict"]) == "CERTIFIED_VALID" else 0.0)
        drifts.append(0.0 if verdict == str(vec["verdict"]) else 1.0)

    else:
        mismatches.append(f"{vid}: unknown kind {kind}")

    return len(mismatches) == 0, mismatches


def run_parity(
    vectors_path: pathlib.Path,
    receipt_path: pathlib.Path | None = None,
) -> dict[str, Any]:
    raw = vectors_path.read_bytes()
    payload = json.loads(raw.decode("utf-8"))
    vectors = payload["vectors"]
    lean_floats: list[float] = []
    py_floats: list[float] = []
    drifts: list[float] = []
    passed = 0
    all_mismatches: list[str] = []
    per_family: dict[str, dict[str, int]] = {}

    for vec in vectors:
        fam = str(vec["family"])
        bucket = per_family.setdefault(fam, {"total": 0, "passed": 0})
        bucket["total"] += 1
        ok, errs = verify_vector(vec, lean_floats, py_floats, drifts)
        if ok:
            passed += 1
            bucket["passed"] += 1
        else:
            all_mismatches.extend(errs)

    total = len(vectors)
    agreement = passed / total if total else 0.0
    max_drift = max(drifts) if drifts else 0.0
    r_val = _pearson_r(lean_floats, py_floats)
    receipt: dict[str, Any] = {
        "schema_version": "eclosurecert.parity_receipt.v1",
        "paper_arxiv": "2610.35821",
        "vectors_sha256": hashlib.sha256(raw).hexdigest(),
        "total_vectors": total,
        "passed_vectors": passed,
        "scalar_comparisons": len(drifts),
        "agreement_rate": agreement,
        "pearson_r": r_val,
        "max_abs_drift": max_drift,
        "per_family": per_family,
        "mismatches": all_mismatches,
        "status": "PASS" if (passed == total and total >= 128 and max_drift == 0.0) else "FAIL",
    }
    if receipt_path is not None:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean-to-Python golden vector parity.")
    parser.add_argument(
        "--vectors",
        type=pathlib.Path,
        default=REPO_ROOT / "artifacts" / "golden_vectors.json",
    )
    parser.add_argument(
        "--write-receipt",
        type=pathlib.Path,
        default=REPO_ROOT / "artifacts" / "parity_receipt.json",
    )
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--pretty", action="store_true")
    args = parser.parse_args()

    receipt = run_parity(args.vectors, args.write_receipt)
    print(json.dumps(receipt, indent=2 if args.pretty else None, sort_keys=True))
    if args.strict and receipt["status"] != "PASS":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
