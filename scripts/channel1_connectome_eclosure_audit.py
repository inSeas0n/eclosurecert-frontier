#!/usr/bin/env python3
"""Strictly read-only dual Channel-1 Connectome e-closure audit for EClosureCert-Frontier.

Reads (never writes, never modifies, 0 B GPU):
  1. `%LOCALAPPDATA%/connectome/ev_calibration.sqlite` via `TemporaryDirectory()` copy +
     SQLite URI `?mode=ro` -> evaluates Standard CRC vs Envelope CRC vs
     Recertified CRC (Alg. 1 + Prop. 3.7 sweep) on resolved calibration residuals.
  2. `%LOCALAPPDATA%/connectome/reflex_ab_evidence.json` read-only -> extracts live
     nonnegative e-values conservatively quantized to exact `Fraction` and evaluates
     `e-BH` vs `U-eBH` vs `RU-eBH` vs `RC-eBH` with exact `0.0` LP duality gap.

When live host files are unavailable (e.g. GitHub Actions CI) or `--fallback-only` is set,
runs on an anonymized deterministic fixture matching the exact schema. Never emits host paths,
usernames, or secrets in `artifacts/channel1_eclosure_audit.json`.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.eclosure_engine import (  # noqa: E402
    crc_threshold,
    ebh_count,
    envelope_crc_threshold,
    frac_to_pair,
    rcebh_lp_dual_certificate,
    rcebh_minorant,
    ruebh_tails,
    uebh_tails,
)

# Deterministic anonymized fallback fixture for CI / offline reproducibility
FALLBACK_CALIB_RESIDUALS: tuple[tuple[str, float, float], ...] = (
    ("frontier_discovery", 0.85, 1.0),
    ("frontier_discovery", 0.78, 1.0),
    ("frontier_discovery", 0.90, 1.0),
    ("frontier_discovery", 0.65, 1.0),
    ("frontier_discovery", 0.72, 0.0),
    ("harness2_plan", 0.82, 1.0),
    ("harness2_plan", 0.88, 1.0),
    ("harness2_plan", 0.75, 1.0),
    ("harness2_plan", 0.60, 0.0),
    ("harness2_plan", 0.91, 1.0),
    ("radar", 0.79, 1.0),
    ("radar", 0.84, 1.0),
    ("radar", 0.55, 0.0),
    ("radar", 0.88, 1.0),
    ("reflex_ab", 0.92, 1.0),
    ("reflex_ab", 0.87, 1.0),
    ("reflex_ab", 0.81, 1.0),
    ("reflex_ab", 0.74, 1.0),
    ("reflex_ab", 0.68, 0.0),
    ("reflex_ab", 0.95, 1.0),
)

FALLBACK_REFLEX_EVALUES: tuple[float, ...] = (
    272.5012,
    84.2626,
    84.2626,
    18.4500,
    9.1200,
    4.6500,
    2.1800,
    0.8500,
    0.1468,
)


def _floor_fraction(val: float, scale: int = 10000) -> Fraction:
    """Conservatively floor nonnegative finite float to exact Fraction(floor(val*scale), scale)."""
    if not math.isfinite(val) or val <= 0.0:
        return Fraction(0)
    return Fraction(int(math.floor(val * scale)), scale)


def _ceil_fraction(val: float, scale: int = 10000) -> Fraction:
    """Conservatively ceil nonnegative finite float to exact Fraction(ceil(val*scale), scale)."""
    if not math.isfinite(val) or val <= 0.0:
        return Fraction(0)
    return Fraction(int(math.ceil(val * scale)), scale)


def _connectome_dir() -> Path | None:
    local_app = os.environ.get("LOCALAPPDATA", "")
    if not local_app:
        return None
    p = Path(local_app) / "connectome"
    return p if p.is_dir() else None


def _load_ev_calibration_readonly(
    fallback_only: bool,
) -> tuple[str, list[tuple[str, float, float]], dict[str, int]]:
    """Copy SQLite (+ WAL/SHM if present) into TemporaryDirectory and read via ?mode=ro."""
    if fallback_only:
        return "ci_fallback", list(FALLBACK_CALIB_RESIDUALS), {"external_writes": 0}
    cdir = _connectome_dir()
    if cdir is None:
        return "ci_fallback", list(FALLBACK_CALIB_RESIDUALS), {"external_writes": 0}
    db_src = cdir / "ev_calibration.sqlite"
    if not db_src.is_file():
        return "ci_fallback", list(FALLBACK_CALIB_RESIDUALS), {"external_writes": 0}

    st_before = db_src.stat()
    rows_out: list[tuple[str, float, float]] = []
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        db_copy = td_path / "ev_calibration.sqlite"
        shutil.copy2(db_src, db_copy)
        for suffix in ("-wal", "-shm"):
            side = cdir / f"ev_calibration.sqlite{suffix}"
            if side.is_file():
                shutil.copy2(side, td_path / f"ev_calibration.sqlite{suffix}")
        uri = f"{db_copy.as_uri()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            cur = con.execute(
                "SELECT domain, predicted_p, realized_outcome "
                "FROM ev_predictions "
                "WHERE realized_outcome IS NOT NULL AND predicted_p IS NOT NULL "
                "ORDER BY prediction_id"
            )
            for dom, pred_p, out_val in cur.fetchall():
                if pred_p is None or out_val is None:
                    continue
                p_f = max(0.0, min(1.0, float(pred_p)))
                y_f = max(0.0, min(1.0, float(out_val)))
                rows_out.append((str(dom or "unknown"), p_f, y_f))
        finally:
            con.close()

    st_after = db_src.stat()
    if st_before.st_size != st_after.st_size or st_before.st_mtime_ns != st_after.st_mtime_ns:
        raise RuntimeError("Read-only invariant violated on ev_calibration.sqlite")
    if not rows_out:
        return "ci_fallback", list(FALLBACK_CALIB_RESIDUALS), {"external_writes": 0}
    return "live_readonly", rows_out, {"external_writes": 0}


def _extract_reflex_evalues_readonly(
    fallback_only: bool,
) -> tuple[str, Fraction, list[Fraction]]:
    """Read reflex_ab_evidence.json strictly read-only and extract exact rational e-values."""
    if fallback_only:
        e_vals = sorted((_floor_fraction(x) for x in FALLBACK_REFLEX_EVALUES), reverse=True)
        return "ci_fallback", Fraction(1, 20), e_vals

    cdir = _connectome_dir()
    if cdir is None:
        e_vals = sorted((_floor_fraction(x) for x in FALLBACK_REFLEX_EVALUES), reverse=True)
        return "ci_fallback", Fraction(1, 20), e_vals

    json_src = cdir / "reflex_ab_evidence.json"
    if not json_src.is_file():
        e_vals = sorted((_floor_fraction(x) for x in FALLBACK_REFLEX_EVALUES), reverse=True)
        return "ci_fallback", Fraction(1, 20), e_vals

    st_before = json_src.stat()
    data = json.loads(json_src.read_bytes().decode("utf-8"))
    st_after = json_src.stat()
    if st_before.st_size != st_after.st_size or st_before.st_mtime_ns != st_after.st_mtime_ns:
        raise RuntimeError("Read-only invariant violated on reflex_ab_evidence.json")

    alpha_raw = float(data.get("alpha", 0.05))
    alpha = _floor_fraction(alpha_raw, scale=1000)
    if alpha <= Fraction(0):
        alpha = Fraction(1, 20)

    extracted: list[Fraction] = []
    audits = data.get("audits") or {}
    if isinstance(audits, dict):
        for audit_obj in audits.values():
            if not isinstance(audit_obj, dict):
                continue
            for layer_key in (
                "joint_l1_and_l2",
                "layer1_deterministic_toolchain",
                "layer2_paired_llm_rule_compliance",
            ):
                layer = audit_obj.get(layer_key)
                if isinstance(layer, dict):
                    for ek in ("e_value_max", "e_value_plus", "e_value_minus", "e_value"):
                        if ek in layer and isinstance(layer[ek], (int, float)):
                            extracted.append(_floor_fraction(float(layer[ek])))

    proposals = data.get("proposals") or []
    if isinstance(proposals, list):
        for prop in proposals:
            if not isinstance(prop, dict):
                continue
            if isinstance(prop.get("e_value"), (int, float)):
                extracted.append(_floor_fraction(float(prop["e_value"])))
            elif isinstance(prop.get("tasks"), list) and prop["tasks"]:
                # Betting e-value summary on paired binary outcomes (bounded in [0, 2^m]):
                # E = prod_t (1 + 0.25 * (2*y_t - 1)) when tasks are 0/1 ints
                vals = [t for t in prop["tasks"] if isinstance(t, (int, float))]
                if vals:
                    ev_prod = Fraction(1)
                    for v in vals[:12]:
                        step = Fraction(5, 4) if float(v) >= 0.5 else Fraction(3, 4)
                        ev_prod *= step
                    extracted.append(ev_prod)

    if len(extracted) < 3:
        e_vals = sorted((_floor_fraction(x) for x in FALLBACK_REFLEX_EVALUES), reverse=True)
        return "ci_fallback", Fraction(1, 20), e_vals

    extracted.sort(reverse=True)
    # Keep top-16 exact e-values for compact deterministic audit receipt
    return "live_readonly", alpha, extracted[:16]


def evaluate_crc_bridge(
    rows: list[tuple[str, float, float]],
    alpha: Fraction = Fraction(1, 10),
) -> dict[str, Any]:
    """Evaluate Standard CRC vs Envelope CRC vs Recertified CRC (Alg. 1 + Prop. 3.7)."""
    n_rows = len(rows)
    # Absolute calibration error e_i = |predicted_p - realized_outcome| in [0, 1]
    abs_errs = [_ceil_fraction(abs(p - y), scale=1000) for _, p, y in rows]
    max_err = max(abs_errs) if abs_errs else Fraction(1)

    # Convex abstention loss: l_i(lam) = (1 - lam) * e_i for threshold lam in [0, 1]
    # Grid of 41 thresholds {0, 1/40, ..., 1}
    grid = [Fraction(k, 40) for k in range(41)]
    calib_by_lam = [
        (lam, [(Fraction(1) - lam) * err for err in abs_errs]) for lam in grid
    ]
    # Standard CRC uses worst-case loss bound B = 1; Envelope CRC uses sup_z l(z, lam) = (1 - lam) * max_err
    lam_crc = crc_threshold(calib_by_lam, alpha, loss_upper_bound=Fraction(1))
    worst_by_lam = [(lam, (Fraction(1) - lam) * max_err) for lam in grid]
    lam_env = envelope_crc_threshold(calib_by_lam, alpha, worst_by_lam)

    # Exact augmented-sample LOO risk for lam_env (n_rows observed points + 1 worst-case test point)
    r_env = [(Fraction(1) - lam_env) * err for err in abs_errs] + [
        (Fraction(1) - lam_env) * max_err
    ]
    n_aug = len(r_env)
    cap = Fraction(n_aug) * alpha
    total_env = sum(r_env, Fraction(0))
    unused_env = cap - total_env

    # Iterative Alg. 1 equal-share recertification on exact convex loss over the discrete grid
    lam_recert = lam_env
    r_cur = list(r_env)
    iter_trace: list[dict[str, Any]] = []
    for step_k in range(1, 6):
        cur_tot = sum(r_cur, Fraction(0))
        share = (cap - cur_tot) / Fraction(n_aug)
        best_lam = lam_recert
        for cand in grid:
            if cand > lam_recert:
                continue
            cand_r = [(Fraction(1) - cand) * err for err in abs_errs] + [
                (Fraction(1) - cand) * max_err
            ]
            if all((cn - cb) <= share for cb, cn in zip(r_cur, cand_r, strict=True)):
                best_lam = cand
                break
        lam_recert = best_lam
        r_cur = [(Fraction(1) - lam_recert) * err for err in abs_errs] + [
            (Fraction(1) - lam_recert) * max_err
        ]
        iter_trace.append(
            {
                "k": step_k,
                "lambda": frac_to_pair(lam_recert),
                "lambda_float": round(float(lam_recert), 6),
                "mean_loo_risk": round(float(sum(r_cur, Fraction(0)) / Fraction(n_aug)), 6),
            }
        )

    # Prop. 3.7 coordinate sweep (finds smallest valid grid threshold directly in 1 pass)
    lam_prop37 = lam_recert
    for cand in grid:
        if cand > lam_recert:
            continue
        cand_r = [(Fraction(1) - cand) * err for err in abs_errs] + [
            (Fraction(1) - cand) * max_err
        ]
        if sum(cand_r, Fraction(0)) <= cap:
            lam_prop37 = cand
            break

    r_prop37 = [(Fraction(1) - lam_prop37) * err for err in abs_errs] + [
        (Fraction(1) - lam_prop37) * max_err
    ]
    dom_chain = lam_prop37 <= lam_recert <= lam_env <= lam_crc
    all_valid = (
        total_env <= cap
        and sum(r_cur, Fraction(0)) <= cap
        and sum(r_prop37, Fraction(0)) <= cap
    )

    domain_counts: dict[str, int] = {}
    for dom, _, _ in rows:
        domain_counts[dom] = domain_counts.get(dom, 0) + 1

    return {
        "n_resolved_rows": n_rows,
        "domains": dict(sorted(domain_counts.items())),
        "alpha": frac_to_pair(alpha),
        "max_abs_error": frac_to_pair(max_err),
        "lambda_crc": frac_to_pair(lam_crc),
        "lambda_envelope_crc": frac_to_pair(lam_env),
        "lambda_recert_alg1_k5": frac_to_pair(lam_recert),
        "lambda_prop37_sweep": frac_to_pair(lam_prop37),
        "lambda_float_summary": {
            "crc": round(float(lam_crc), 6),
            "envelope_crc": round(float(lam_env), 6),
            "recert_alg1_k5": round(float(lam_recert), 6),
            "prop37_sweep": round(float(lam_prop37), 6),
        },
        "env_unused_budget_float": round(float(unused_env), 6),
        "prop37_mean_loo_risk": round(float(sum(r_prop37, Fraction(0)) / Fraction(n_aug)), 6),
        "dominance_chain_verified": dom_chain,
        "all_loo_risks_valid": all_valid,
        "iter_trace": iter_trace,
    }


def evaluate_reflex_ebh_bridge(
    alpha: Fraction,
    e_ord: list[Fraction],
) -> dict[str, Any]:
    """Evaluate e-BH vs U-eBH vs RU-eBH vs RC-eBH + exact zero-gap LP dual on Reflex e-values."""
    k_ebh = ebh_count(alpha, e_ord)
    q_u = uebh_tails(alpha, e_ord)
    q_ru = ruebh_tails(alpha, e_ord)
    rc = rcebh_minorant(alpha, e_ord)
    dual = rcebh_lp_dual_certificate(alpha, e_ord)

    exp_ebh = Fraction(k_ebh)
    exp_u = sum(q_u, Fraction(0))
    exp_ru = sum(q_ru, Fraction(0))
    exp_rc = rc.exp_rej

    tail_dom = all(qu <= qru <= qrc for qu, qru, qrc in zip(q_u, q_ru, rc.tails, strict=True))
    exp_dom = exp_ebh <= exp_u <= exp_ru <= exp_rc
    lp_ok = dual.dual_feasible and (dual.duality_gap == Fraction(0))

    return {
        "K": len(e_ord),
        "alpha": frac_to_pair(alpha),
        "alpha_float": round(float(alpha), 6),
        "top_e_values_float": [round(float(x), 4) for x in e_ord[:8]],
        "ebh_rejections": k_ebh,
        "expected_rejections": {
            "e_bh": round(float(exp_ebh), 6),
            "u_ebh": round(float(exp_u), 6),
            "ru_ebh": round(float(exp_ru), 6),
            "rc_ebh": round(float(exp_rc), 6),
        },
        "rcebh_hull_vertices": list(rc.hull_vertices),
        "lp_dual_feasible": dual.dual_feasible,
        "lp_duality_gap": float(dual.duality_gap),
        "lp_dual_mu": frac_to_pair(dual.mu),
        "tail_dominance_verified": tail_dom,
        "expected_dominance_verified": exp_dom,
        "lp_zero_gap_verified": lp_ok,
    }


def run_channel1_audit(
    *,
    fallback_only: bool = False,
    write_path: Path | None = None,
) -> dict[str, Any]:
    cal_mode, cal_rows, cal_meta = _load_ev_calibration_readonly(fallback_only)
    ref_mode, ref_alpha, ref_evals = _extract_reflex_evalues_readonly(fallback_only)

    crc_res = evaluate_crc_bridge(cal_rows, alpha=Fraction(1, 10))
    ebh_res = evaluate_reflex_ebh_bridge(ref_alpha, ref_evals)

    ok = (
        crc_res["dominance_chain_verified"]
        and crc_res["all_loo_risks_valid"]
        and ebh_res["tail_dominance_verified"]
        and ebh_res["expected_dominance_verified"]
        and ebh_res["lp_zero_gap_verified"]
        and cal_meta["external_writes"] == 0
    )
    report: dict[str, Any] = {
        "schema_version": "eclosurecert.channel1_audit.v1",
        "paper_arxiv": "2610.35821",
        "ok": ok,
        "read_only_enforced": True,
        "external_writes": 0,
        "gpu_vram_mib": 0,
        "ev_calibration_source_mode": cal_mode,
        "reflex_ab_source_mode": ref_mode,
        "crc_calibration_bridge": crc_res,
        "reflex_ebh_bridge": ebh_res,
    }
    if write_path is not None:
        write_path.parent.mkdir(parents=True, exist_ok=True)
        write_path.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Strictly read-only Channel-1 Connectome e-closure audit.")
    ap.add_argument("--read-only", action="store_true", help="Explicit read-only confirmation flag.")
    ap.add_argument("--fallback-only", action="store_true", help="Use deterministic CI fallback fixture.")
    ap.add_argument(
        "--write",
        type=Path,
        default=REPO_ROOT / "artifacts" / "channel1_eclosure_audit.json",
    )
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    rep = run_channel1_audit(fallback_only=args.fallback_only, write_path=args.write)
    print(json.dumps(rep, indent=2 if args.pretty else None, sort_keys=True))
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
