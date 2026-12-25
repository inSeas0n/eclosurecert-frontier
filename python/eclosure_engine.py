"""Stdlib-only exact-rational engine for #90 EClosureCert-Frontier (arXiv:2610.35821).

Implements exact `fractions.Fraction` counterparts to every formalized construct in
Bai & Ramdas (arXiv:2610.35821):
  - Pillar 1: Generalized e-closure menu check (Thm. 2.1) & conditional recertification (Prop. 2.2)
  - Pillar 2: LOO CRC equal-share recertification (Lem. 3.1, Thm. 3.2, Alg. 1) & exact
              two-type contraction recurrence (Thm. 3.5, Prop. 3.6, Table 1)
  - Pillar 3: Count-weighted nonconvex sweep (Prop. 3.7, App. B.5) & exact charge accounting
              identities (Secs. 4.1-4.3)
  - Pillar 4: Deterministic e-BH, U-eBH, closed-form RU-eBH (Prop. 4.1, Alg. 2), O(K)
              greatest-convex-minorant RC-eBH (Prop. 4.2, Eq. 4.8), exact zero-gap LP-dual
              certificate `(lambda, mu)`, and Remark 4.4 random-T evaluation
  - Pillar 5: Outward IEEE-754 float64 interval arithmetic (`math.nextafter`) & fail-closed
              3-way certification gate (`CERTIFIED_VALID`, `CERTIFIED_INVALID`,
              `UNRESOLVED_NUMERICAL`)

Strictly stdlib-only (0 third-party imports, 0 GPU usage).
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

IntervalVerdict = Literal[
    "CERTIFIED_VALID",
    "CERTIFIED_INVALID",
    "UNRESOLVED_NUMERICAL",
]

APP_B5_GRID: tuple[Fraction, ...] = (
    Fraction(1, 10),
    Fraction(1, 4),
    Fraction(2, 5),
    Fraction(1, 2),
    Fraction(1, 1),
)


def to_fraction(val: Fraction | int | float | str | Sequence[int]) -> Fraction:
    """Convert `[num, den]`, `int`, `str`, `float`, or `Fraction` to exact `Fraction`."""
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, float):
        return Fraction(val)
    if len(val) != 2:
        raise ValueError(f"Expected [num, den] pair, got length {len(val)}")
    num, den = int(val[0]), int(val[1])
    if den <= 0:
        raise ValueError(f"Denominator must be positive, got {den}")
    return Fraction(num, den)


def frac_to_pair(q: Fraction) -> list[int]:
    """Serialize exact reduced `Fraction` to canonical `[num, den]` pair."""
    return [int(q.numerator), int(q.denominator)]


# ---------------------------------------------------------------------------
# Pillar 1: Generalized e-Closure (Thm. 2.1) & Conditional Recertification (Prop. 2.2)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EClosureMenuResult:
    exp_e: Fraction
    exp_loss: Fraction
    e_valid: bool
    action_certified: bool
    risk_controlled: bool


def check_eclosure_menu(
    alpha: Fraction,
    probs: Sequence[Fraction],
    e_vals: Sequence[Fraction],
    losses: Sequence[Fraction],
) -> EClosureMenuResult:
    """Evaluate Theorem 2.1 finite-support e-closure certification."""
    if not (len(probs) == len(e_vals) == len(losses)):
        raise ValueError("probs, e_vals, and losses must have identical lengths")
    exp_e = sum((p * e for p, e in zip(probs, e_vals, strict=True)), Fraction(0))
    exp_loss = sum((p * loss for p, loss in zip(probs, losses, strict=True)), Fraction(0))
    e_valid = exp_e <= Fraction(1)
    action_certified = all(loss <= alpha * e for loss, e in zip(losses, e_vals, strict=True))
    risk_controlled = exp_loss <= alpha
    return EClosureMenuResult(
        exp_e=exp_e,
        exp_loss=exp_loss,
        e_valid=e_valid,
        action_certified=action_certified,
        risk_controlled=risk_controlled,
    )


@dataclass(frozen=True)
class CondRecertResult:
    exp_g_plus_w: Fraction
    assumptions_ok: bool
    risk_controlled: bool


def check_cond_recert(
    alpha: Fraction,
    probs: Sequence[Fraction],
    g_cond: Sequence[Fraction],
    h_bound: Sequence[Fraction],
    b_bound: Sequence[Fraction],
    w_cond: Sequence[Fraction],
) -> CondRecertResult:
    """Evaluate Proposition 2.2 conditional recertification budget check."""
    n = len(probs)
    if not (len(g_cond) == len(h_bound) == len(b_bound) == len(w_cond) == n):
        raise ValueError("All conditional recertification vectors must share length")
    exp_gw = sum((p * (g + w) for p, g, w in zip(probs, g_cond, w_cond, strict=True)), Fraction(0))
    exp_b = sum((p * b for p, b in zip(probs, b_bound, strict=True)), Fraction(0))
    slack_ok = all(
        Fraction(0) <= w <= (b - h) for h, b, w in zip(h_bound, b_bound, w_cond, strict=True)
    )
    g_le_h = all(g <= h for g, h in zip(g_cond, h_bound, strict=True))
    assumptions_ok = slack_ok and g_le_h and (exp_b <= alpha)
    return CondRecertResult(
        exp_g_plus_w=exp_gw,
        assumptions_ok=assumptions_ok,
        risk_controlled=exp_gw <= alpha,
    )


# ---------------------------------------------------------------------------
# Pillar 2: LOO CRC Recertification (Lem. 3.1, Thm. 3.2, Alg. 1) & Two-Type Contraction
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CrcLooStepResult:
    total_base: Fraction
    total_new: Fraction
    budget_cap: Fraction
    unused_budget: Fraction
    equal_share: Fraction
    equal_budgets: tuple[Fraction, ...]
    base_valid: bool
    step_feasible: bool
    new_valid: bool


def crc_loo_step(
    r_base: Sequence[Fraction],
    r_new: Sequence[Fraction],
    alpha: Fraction,
) -> CrcLooStepResult:
    """Evaluate Lemma 3.1 / Theorem 3.2 equal-share LOO CRC recertification step."""
    m = len(r_base)
    if m == 0 or len(r_new) != m:
        raise ValueError("r_base and r_new must be nonempty and have equal length n+1")
    total_base = sum(r_base, Fraction(0))
    total_new = sum(r_new, Fraction(0))
    budget_cap = Fraction(m) * alpha
    unused_budget = budget_cap - total_base
    equal_share = unused_budget / Fraction(m)
    equal_budgets = tuple(r + equal_share for r in r_base)
    base_valid = total_base <= budget_cap
    step_feasible = all((rn - rb) <= equal_share for rb, rn in zip(r_base, r_new, strict=True))
    new_valid = total_new <= budget_cap
    return CrcLooStepResult(
        total_base=total_base,
        total_new=total_new,
        budget_cap=budget_cap,
        unused_budget=unused_budget,
        equal_share=equal_share,
        equal_budgets=equal_budgets,
        base_valid=base_valid,
        step_feasible=step_feasible,
        new_valid=new_valid,
    )


def crc_threshold(
    calib_losses_at_lambda: Sequence[tuple[Fraction, Sequence[Fraction]]],
    alpha: Fraction,
    loss_upper_bound: Fraction = Fraction(1),
) -> Fraction:
    """Standard CRC threshold: smallest lambda with (sum_i l_i(lam) + B)/(n+1) <= alpha."""
    if not calib_losses_at_lambda:
        raise ValueError("Candidate grid must be nonempty")
    ordered = sorted(calib_losses_at_lambda, key=lambda kv: kv[0])
    for lam, losses in ordered:
        n = len(losses)
        if (sum(losses, Fraction(0)) + loss_upper_bound) <= Fraction(n + 1) * alpha:
            return lam
    return ordered[-1][0]


def envelope_crc_threshold(
    calib_losses_at_lambda: Sequence[tuple[Fraction, Sequence[Fraction]]],
    alpha: Fraction,
    worst_test_loss_at_lambda: Sequence[tuple[Fraction, Fraction]],
) -> Fraction:
    """Envelope CRC (Yeh et al. 2025): replaces constant B by sup_z l(z, lam)."""
    if not calib_losses_at_lambda:
        raise ValueError("Candidate grid must be nonempty")
    worst_map = dict(worst_test_loss_at_lambda)
    ordered = sorted(calib_losses_at_lambda, key=lambda kv: kv[0])
    for lam, losses in ordered:
        n = len(losses)
        w = worst_map[lam]
        if (sum(losses, Fraction(0)) + w) <= Fraction(n + 1) * alpha:
            return lam
    return ordered[-1][0]


@dataclass(frozen=True)
class TwoTypeCtrl:
    a_hh: Fraction
    a_hl: Fraction
    a_ll: Fraction


def two_type_constraints(ctrl: TwoTypeCtrl) -> dict[str, Fraction]:
    """Exact augmented-sample totals T_A(S) for the 4 multisets HHH, HHL, HLL, LLL (App. B.5)."""
    h = Fraction(1) - ctrl.a_hh
    u = Fraction(1) - ctrl.a_hl
    v = Fraction(1) - ctrl.a_ll
    return {
        "c_HHH": Fraction(3) * h,
        "c_HHL": Fraction(2) * u + Fraction(1, 2) * h,
        "c_HLL": u + v,
        "c_LLL": Fraction(3, 2) * v,
    }


def two_type_valid(ctrl: TwoTypeCtrl) -> bool:
    """Exact validity check for the two-type model (alpha = 1/2, cap = (n+1)*alpha = 3/2)."""
    if not (
        Fraction(0) <= ctrl.a_hh <= Fraction(1)
        and Fraction(0) <= ctrl.a_hl <= Fraction(1)
        and Fraction(0) <= ctrl.a_ll <= Fraction(1)
    ):
        return False
    cap = Fraction(3, 2)
    c = two_type_constraints(ctrl)
    return (
        c["c_HHH"] <= cap
        and c["c_HHL"] <= cap
        and c["c_HLL"] <= cap
        and c["c_LLL"] <= cap
    )


def two_type_r_step(ctrl: TwoTypeCtrl) -> TwoTypeCtrl:
    """Exact continuous Alg. 1 operator R on the two-type model (verbatim Lean twoTypeRecertStep)."""
    h = Fraction(1) - ctrl.a_hh
    u = Fraction(1) - ctrl.a_hl
    v = Fraction(1) - ctrl.a_ll
    bgt = Fraction(3, 2)
    third = Fraction(1, 3)
    d_hhh = bgt - Fraction(3) * h
    d_hhl = bgt - (Fraction(2) * u + Fraction(1, 2) * h)
    d_hll = bgt - (u + v)
    d_lll = bgt - bgt * v
    h_new = min(Fraction(1), h + third * d_hhh, h + Fraction(2) * third * d_hhl)
    u_new = min(Fraction(1), u + third * d_hhl, u + Fraction(2) * third * d_hll)
    v_new = min(Fraction(1), v + third * d_hll, v + Fraction(2) * third * d_lll)
    return TwoTypeCtrl(
        a_hh=Fraction(1) - h_new,
        a_hl=Fraction(1) - u_new,
        a_ll=Fraction(1) - v_new,
    )


def two_type_iter(k: int) -> TwoTypeCtrl:
    """Exact k-th iterate A^(k) starting from A^(0) = A_env = (1/2, 2/5, 1/4) (Table 1)."""
    cur = TwoTypeCtrl(Fraction(1, 2), Fraction(2, 5), Fraction(1, 4))
    for _ in range(k):
        cur = two_type_r_step(cur)
    return cur


# ---------------------------------------------------------------------------
# Pillar 3: Nonconvex Count-Weighted Sweep (Prop. 3.7, App. B.5) & Charge Accounting
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Prop37UpdateResult:
    delta: Fraction
    cost: Fraction
    t_new: Fraction
    feasible: bool


def prop37_count_update(
    n: int,
    nu: int,
    t_old: Fraction,
    l_new: Fraction,
    l_old: Fraction,
    alpha: Fraction,
) -> Prop37UpdateResult:
    """Evaluate Proposition 3.7 (Eq. 3.13) count-weighted single-entry update."""
    cap = Fraction(n + 1) * alpha
    delta = cap - t_old
    cost = Fraction(nu + 1) * (l_new - l_old)
    t_new = t_old + cost
    return Prop37UpdateResult(
        delta=delta,
        cost=cost,
        t_new=t_new,
        feasible=(cost <= delta),
    )


def two_type_grid_r_step(
    ctrl: TwoTypeCtrl,
    grid: Sequence[Fraction] = APP_B5_GRID,
) -> TwoTypeCtrl:
    """Discrete-grid Alg. 1 operator R_grid on the two-type model (verbatim Lean twoTypeGridRStep)."""
    cont = two_type_r_step(ctrl)
    ordered = sorted(grid)
    a_hh = next((a for a in ordered if cont.a_hh <= a <= ctrl.a_hh), ctrl.a_hh)
    a_hl = next((a for a in ordered if cont.a_hl <= a <= ctrl.a_hl), ctrl.a_hl)
    a_ll = next((a for a in ordered if cont.a_ll <= a <= ctrl.a_ll), ctrl.a_ll)
    return TwoTypeCtrl(a_hh=a_hh, a_hl=a_hl, a_ll=a_ll)


def two_type_grid_prop37_sweep(
    ctrl: TwoTypeCtrl,
    grid: Sequence[Fraction] = APP_B5_GRID,
) -> TwoTypeCtrl:
    """Exact 1-pass Proposition 3.7 coordinate sweep in order (HH -> HL -> LL) on `grid`."""
    ordered = sorted(grid)
    a_hh = next(
        (
            a
            for a in ordered
            if a <= ctrl.a_hh and two_type_valid(TwoTypeCtrl(a, ctrl.a_hl, ctrl.a_ll))
        ),
        ctrl.a_hh,
    )
    a_hl = next(
        (
            a
            for a in ordered
            if a <= ctrl.a_hl and two_type_valid(TwoTypeCtrl(a_hh, a, ctrl.a_ll))
        ),
        ctrl.a_hl,
    )
    a_ll = next(
        (
            a
            for a in ordered
            if a <= ctrl.a_ll and two_type_valid(TwoTypeCtrl(a_hh, a_hl, a))
        ),
        ctrl.a_ll,
    )
    return TwoTypeCtrl(a_hh=a_hh, a_hl=a_hl, a_ll=a_ll)


@dataclass(frozen=True)
class ChargeAccountingResult:
    tails: tuple[Fraction, ...]
    charges: tuple[Fraction, ...]
    cum_charges: tuple[Fraction, ...]
    exp_rej: Fraction
    sum_tails: Fraction
    sum_odd_charges: Fraction
    sum_weighted_cum: Fraction


def charge_accounting(pk: Sequence[Fraction]) -> ChargeAccountingResult:
    """Exact Section 4.3 charge accounting identities for any boosting distribution `pk`."""
    k_len = len(pk)
    tails = tuple(sum(pk[r:], Fraction(0)) for r in range(k_len))
    charges = tuple(
        sum((pk[k] / Fraction(k + 1) for k in range(r, k_len)), Fraction(0))
        for r in range(k_len)
    )
    cum_charges = tuple(sum(charges[s:], Fraction(0)) for s in range(k_len))
    exp_rej = sum((Fraction(k + 1) * pk[k] for k in range(k_len)), Fraction(0))
    sum_tails = sum(tails, Fraction(0))
    sum_odd = sum((Fraction(2 * r + 1) * charges[r] for r in range(k_len)), Fraction(0))
    sum_weighted_cum = sum(
        ((Fraction(1) if s == 0 else Fraction(2)) * cum_charges[s] for s in range(k_len)),
        Fraction(0),
    )
    return ChargeAccountingResult(
        tails=tails,
        charges=charges,
        cum_charges=cum_charges,
        exp_rej=exp_rej,
        sum_tails=sum_tails,
        sum_odd_charges=sum_odd,
        sum_weighted_cum=sum_weighted_cum,
    )


# ---------------------------------------------------------------------------
# Pillar 4: e-BH, U-eBH, RU-eBH (Prop. 4.1), RC-eBH (Prop. 4.2) & LP Dual
# ---------------------------------------------------------------------------


def ebh_count(alpha: Fraction, e_ord: Sequence[Fraction]) -> int:
    """Deterministic e-BH rejection count max({k : k * e_[k] >= K / alpha} U {0})."""
    k_len = len(e_ord)
    best = 0
    for r in range(k_len):
        if alpha * Fraction(r + 1) * e_ord[r] >= Fraction(k_len):
            best = r + 1
    return best


def uebh_tails(alpha: Fraction, e_ord: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """U-eBH exact tail probabilities q_U_r = min(1, (alpha/K) * max_{k>=r} (k+1)*e_k) (Eq. 4.3)."""
    k_len = len(e_ord)
    if k_len == 0:
        return ()
    scale = alpha / Fraction(k_len)
    out: list[Fraction] = [Fraction(0)] * k_len
    running_max = Fraction(0)
    for r in range(k_len - 1, -1, -1):
        term = Fraction(r + 1) * e_ord[r]
        if term > running_max:
            running_max = term
        out[r] = min(Fraction(1), scale * running_max)
    return tuple(out)


def ruebh_tails(alpha: Fraction, e_ord: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """Closed-form RU-eBH tail probabilities (Prop. 4.1, Alg. 2, Eq. 4.5)."""
    k_len = len(e_ord)
    if k_len == 0:
        return ()
    scale = alpha / Fraction(k_len)
    suffix = Fraction(0)
    out: list[Fraction] = [Fraction(0)] * k_len
    for r in range(k_len - 1, -1, -1):
        val = scale * (Fraction(r + 1) * e_ord[r] + suffix)
        out[r] = min(Fraction(1), val)
        suffix += e_ord[r]
    return tuple(out)


def ruebh_pk(alpha: Fraction, e_ord: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """Closed-form RU-eBH point-mass distribution p*_k = q*_k - q*_{k+1} (Lem. C.1)."""
    q = ruebh_tails(alpha, e_ord)
    k_len = len(q)
    return tuple(
        q[k] - (q[k + 1] if k + 1 < k_len else Fraction(0)) for k in range(k_len)
    )


def rcebh_beta(alpha: Fraction, e_ord: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """Cap sequence beta_0..beta_K (beta_0 = min(1, alpha*m_1), beta_s = alpha*m_{s+1}, beta_K = 0)."""
    k_len = len(e_ord)
    suffix_sums: list[Fraction] = [Fraction(0)] * (k_len + 1)
    for s in range(k_len - 1, -1, -1):
        suffix_sums[s] = e_ord[s] + suffix_sums[s + 1]
    betas: list[Fraction] = []
    for s in range(k_len):
        val = alpha * suffix_sums[s] / Fraction(k_len - s)
        betas.append(min(Fraction(1), val) if s == 0 else val)
    betas.append(Fraction(0))
    return tuple(betas)


@dataclass(frozen=True)
class RcebhMinorantResult:
    betas: tuple[Fraction, ...]
    hull_vertices: tuple[int, ...]
    minorant: tuple[Fraction, ...]
    charges: tuple[Fraction, ...]
    tails: tuple[Fraction, ...]
    pk: tuple[Fraction, ...]
    exp_rej: Fraction


def rcebh_minorant(alpha: Fraction, e_ord: Sequence[Fraction]) -> RcebhMinorantResult:
    """Exact O(K) greatest convex minorant S^#, charges c^#, and tails q^# (Prop. 4.2, Eq. 4.8)."""
    k_len = len(e_ord)
    betas = rcebh_beta(alpha, e_ord)
    stack: list[tuple[int, Fraction]] = []
    for x, y in enumerate(betas):
        while len(stack) >= 2:
            x0, y0 = stack[-2]
            x1, y1 = stack[-1]
            # Pop (x1, y1) iff slope(x0->x1) >= slope(x1->x)
            if (y1 - y0) * Fraction(x - x1) >= (y - y1) * Fraction(x1 - x0):
                stack.pop()
            else:
                break
        stack.append((x, y))

    verts = tuple(x for x, _ in stack)
    minorant_list: list[Fraction] = [Fraction(0)] * (k_len + 1)
    seg_idx = 0
    for s in range(k_len + 1):
        while seg_idx + 1 < len(stack) and s > stack[seg_idx + 1][0]:
            seg_idx += 1
        x0, y0 = stack[seg_idx]
        if seg_idx + 1 < len(stack):
            x1, y1 = stack[seg_idx + 1]
            dx = Fraction(x1 - x0)
            minorant_list[s] = (y0 * Fraction(x1 - s) + y1 * Fraction(s - x0)) / dx
        else:
            minorant_list[s] = y0

    minorant = tuple(minorant_list)
    charges = tuple(minorant[r] - minorant[r + 1] for r in range(k_len))
    tails = tuple(
        Fraction(r + 1) * minorant[r] - Fraction(r) * minorant[r + 1]
        for r in range(k_len)
    )
    pk = tuple(
        tails[k] - (tails[k + 1] if k + 1 < k_len else Fraction(0))
        for k in range(k_len)
    )
    exp_rej = sum(tails, Fraction(0))
    return RcebhMinorantResult(
        betas=betas,
        hull_vertices=verts,
        minorant=minorant,
        charges=charges,
        tails=tails,
        pk=pk,
        exp_rej=exp_rej,
    )


@dataclass(frozen=True)
class LpDualCertificate:
    lam: tuple[Fraction, ...]
    mu: Fraction
    dual_objective: Fraction
    primal_objective: Fraction
    duality_gap: Fraction
    dual_feasible: bool


def rcebh_lp_dual_certificate(
    alpha: Fraction,
    e_ord: Sequence[Fraction],
) -> LpDualCertificate:
    """Construct exact zero-gap LP-dual certificate `(lambda, mu)` for Prop. 4.2(iii).

    From lower convex hull vertices `0 = v_0 < v_1 < ... < v_m = K`:
      - `gamma_0 = v_1`, `gamma_j = v_{j+1} - v_{j-1}` for `1 <= j < m`.
      - If cap `1` binds at `v_0 = 0` (`alpha * m_1 > 1`), set `mu = gamma_0, lam_0 = 0`;
        otherwise set `mu = 0, lam_0 = gamma_0`.
      - Set `lam_{v_j} = gamma_j` for `1 <= j < m`, else `0`.
    Analytically satisfies `sum_{s=0}^{k-1} lam_s * (k - s)/k + mu = k + (k - v_t)(v_{t+1} - k)/k >= k`
    with exact zero duality gap `dual_objective == primal_objective`.
    """
    k_len = len(e_ord)
    res = rcebh_minorant(alpha, e_ord)
    verts = res.hull_vertices
    m = len(verts) - 1
    lam_list = [Fraction(0)] * k_len
    mu = Fraction(0)

    if k_len > 0 and m >= 1:
        raw_alpha_m1 = alpha * sum(e_ord, Fraction(0)) / Fraction(k_len)
        gamma0 = Fraction(verts[1])
        if raw_alpha_m1 > Fraction(1):
            mu = gamma0
        else:
            lam_list[0] = gamma0
        for j in range(1, m):
            vj = verts[j]
            lam_list[vj] = Fraction(verts[j + 1] - verts[j - 1])

    # Compute exact tail means and verify dual feasibility & objective
    suffix_sums = [Fraction(0)] * (k_len + 1)
    for s in range(k_len - 1, -1, -1):
        suffix_sums[s] = e_ord[s] + suffix_sums[s + 1]
    tail_means = [
        suffix_sums[s] / Fraction(k_len - s) for s in range(k_len)
    ]
    dual_obj = (
        sum((lam_list[s] * alpha * tail_means[s] for s in range(k_len)), Fraction(0))
        + mu
    )
    feasible = mu >= Fraction(0) and all(v >= Fraction(0) for v in lam_list)
    if feasible:
        for k_idx in range(k_len):
            k_val = k_idx + 1
            lhs = (
                sum(
                    (
                        lam_list[s] * Fraction(k_val - s, k_val)
                        for s in range(k_val)
                    ),
                    Fraction(0),
                )
                + mu
            )
            if lhs < Fraction(k_val):
                feasible = False
                break

    return LpDualCertificate(
        lam=tuple(lam_list),
        mu=mu,
        dual_objective=dual_obj,
        primal_objective=res.exp_rej,
        duality_gap=dual_obj - res.exp_rej,
        dual_feasible=feasible,
    )


def rem44_random_t_eval(
    alpha: Fraction,
    p0: Fraction,
    e_state0: Sequence[Fraction],
    e_state1: Sequence[Fraction],
) -> dict[str, Fraction | bool]:
    """Evaluate Remark 4.4 two-state random-T selective-inference FDR for RU-eBH vs RC-eBH."""
    p1 = Fraction(1) - p0
    ru0 = charge_accounting(ruebh_pk(alpha, e_state0)).charges[1]
    ru1_charges = charge_accounting(ruebh_pk(alpha, e_state1)).charges
    ru1 = ru1_charges[0] + ru1_charges[1]
    fdr_ru = p0 * ru0 + p1 * ru1

    rc0 = rcebh_minorant(alpha, e_state0).charges[1]
    rc1_charges = rcebh_minorant(alpha, e_state1).charges
    rc1 = rc1_charges[0] + rc1_charges[1]
    fdr_rc = p0 * rc0 + p1 * rc1
    return {
        "fdr_ruebh": fdr_ru,
        "fdr_rcebh": fdr_rc,
        "ruebh_valid": fdr_ru <= alpha,
        "rcebh_valid": fdr_rc <= alpha,
    }


# ---------------------------------------------------------------------------
# Pillar 5: Outward IEEE-754 Float64 Interval Gate (`math.nextafter`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OutwardInterval:
    """Outward-rounded IEEE-754 float64 interval `[lo, hi]` with exact containment."""

    lo: float
    hi: float

    @classmethod
    def from_fraction(cls, q: Fraction) -> OutwardInterval:
        """Enclose exact `Fraction` in a tight outward-rounded float64 interval."""
        f = float(q)
        if not math.isfinite(f):
            raise OverflowError(f"Non-finite float64 enclosure for {q}")
        exact_f = Fraction(f)
        if exact_f == q:
            return cls(lo=f, hi=f)
        if exact_f < q:
            return cls(lo=f, hi=math.nextafter(f, math.inf))
        return cls(lo=math.nextafter(f, -math.inf), hi=f)

    def add(self, other: OutwardInterval) -> OutwardInterval:
        return OutwardInterval(
            lo=math.nextafter(self.lo + other.lo, -math.inf),
            hi=math.nextafter(self.hi + other.hi, math.inf),
        )

    def sub(self, other: OutwardInterval) -> OutwardInterval:
        return OutwardInterval(
            lo=math.nextafter(self.lo - other.hi, -math.inf),
            hi=math.nextafter(self.hi - other.lo, math.inf),
        )

    def mul_nonneg(self, other: OutwardInterval) -> OutwardInterval:
        if self.lo < 0.0 or other.lo < 0.0:
            raise ValueError("mul_nonneg requires nonnegative interval endpoints")
        prod_lo = self.lo * other.lo
        lo = 0.0 if prod_lo == 0.0 else max(0.0, math.nextafter(prod_lo, -math.inf))
        prod_hi = self.hi * other.hi
        hi = 0.0 if prod_hi == 0.0 else math.nextafter(prod_hi, math.inf)
        return OutwardInterval(lo=lo, hi=hi)

    def contains_exact(self, q: Fraction) -> bool:
        return Fraction(self.lo) <= q <= Fraction(self.hi)


def outward_le_gate(
    lhs_lo: Fraction | float,
    lhs_hi: Fraction | float,
    rhs_lo: Fraction | float,
    rhs_hi: Fraction | float,
) -> IntervalVerdict:
    """Fail-closed 3-way outward interval gate matching Lean `outwardLeGate`."""
    l_lo = Fraction(lhs_lo) if not isinstance(lhs_lo, Fraction) else lhs_lo
    l_hi = Fraction(lhs_hi) if not isinstance(lhs_hi, Fraction) else lhs_hi
    r_lo = Fraction(rhs_lo) if not isinstance(rhs_lo, Fraction) else rhs_lo
    r_hi = Fraction(rhs_hi) if not isinstance(rhs_hi, Fraction) else rhs_hi
    if l_hi <= r_lo:
        return "CERTIFIED_VALID"
    if r_hi < l_lo:
        return "CERTIFIED_INVALID"
    return "UNRESOLVED_NUMERICAL"


def sample_randomized_rejections(
    tails: Sequence[Fraction],
    u: float,
) -> int:
    """Paired common-random-number realization kappa(U) = max({r : U <= q_r} U {0})."""
    u_frac = Fraction(u)
    best = 0
    for idx, q_r in enumerate(tails):
        if u_frac <= q_r:
            best = idx + 1
    return best
