"""Continuous-Discrete Bridge & Conditional Obstructions (`Physis.Bridge.ContinuousDiscreteCorrespondence`).

Exact ``fractions.Fraction`` Semantic C14 v3 certificates bound 1-to-1 to all 8 flagship Lean 4
theorems in ``Physis.Bridge.ContinuousDiscreteCorrespondence``.

Mathematical scope:
  - Establishes exact one-step update-operator equality on the nonnegative ray ``x >= 0`` at
    ``tau = 0, r = dt * lam <= 1`` (``PHYSIS-C09``), an exact cross-shunted dual-rail
    co-contraction identity on ``[0, inf)^2`` (``PHYSIS-C10``), all-time uniform error bounds
    for scalar contractive operators ``0 <= L < 1`` (``PHYSIS-C11``), finite-horizon discrete
    Gronwall + quadratic single-step half-grain bounds for scalar ``L > 1`` (``PHYSIS-C12``),
    and five conditional obstructions under the stated fixed-coordinate representation,
    single-edge integer multiplicity alphabet, unadjusted-parameter, and scheduling constraints
    (``PHYSIS-C13``..``PHYSIS-C16``).
  - Does NOT assert global topological nonconjugacy across arbitrary nonlinear homeomorphisms
    or coordinate transformations of the full coupled continuous and discrete architectures
    (recorded explicitly as an open research question).

Every certificate dynamically discharges every Lean hypothesis from the actual inputs (zero
hardcoded ``True`` premises), attaches explicit ``excluded_generalizations``, and returns a
sealed refuted receipt whenever any premise fails.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Optional, Sequence

from .certificates import _seal_receipt
from .developmental import (
    PhysisRefusal,
    admit_exact_fraction,
    admit_permutation,
    admit_vector_exact,
    leaky_field_step_exact,
    perm_vec_exact,
    weber_norm_exact,
)
from .discrete_modal import CANONICAL_G, CANONICAL_GL, _shrink_tau_exact


def pos_cone_weber_step_exact(
    dt: object,
    lam: object,
    eps: object,
    bar_s: object,
    tau: object,
    x: object,
) -> Fraction:
    """Exact ``posConeWeberStep dt lam eps bar_s tau x`` in ``Fraction`` arithmetic."""
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    ef = admit_exact_fraction(eps, "eps")
    bsf = admit_exact_fraction(bar_s, "bar_s")
    tf = admit_exact_fraction(tau, "tau")
    xf = admit_exact_fraction(x, "x")
    den = ef + bsf + xf
    if den <= 0:
        raise PhysisRefusal("Denominator eps + bar_s + x must be strictly positive")
    r = dtf * lamf
    return (Fraction(1, 1) - r) * xf + r * _shrink_tau_exact(xf / den, tf)


def dual_rail_weber_diff_exact(
    eps: object,
    bar_s: object,
    xp: object,
    xm: object,
) -> Fraction:
    """Exact cross-shunted dual-rail difference ``F+(xp, xm) - F-(xp, xm)``."""
    ef = admit_exact_fraction(eps, "eps")
    bsf = admit_exact_fraction(bar_s, "bar_s")
    xpf = admit_exact_fraction(xp, "xp")
    xmf = admit_exact_fraction(xm, "xm")
    den = ef + bsf + xpf + xmf
    if den <= 0:
        raise PhysisRefusal("Denominator eps + bar_s + xp + xm must be strictly positive")
    return (xpf / den) - (xmf / den)


def monomial_response_exact(g: object, g_l: object, w: object, z: object) -> Fraction:
    """Exact single-edge saturating response ``g * w * z / (g_l + g * w * z)``."""
    gf = admit_exact_fraction(g, "g")
    glf = admit_exact_fraction(g_l, "g_l")
    wf = admit_exact_fraction(w, "w")
    zf = admit_exact_fraction(z, "z")
    den = glf + gf * wf * zf
    if den <= 0:
        raise PhysisRefusal("Denominator g_l + g * w * z must be strictly positive")
    return (gf * wf * zf) / den


def mutual_shunt_target_exact(g: object, g_l: object, a: object, b: object) -> Fraction:
    """Exact symmetric 2-node mutual shunt target ``g * a / (g_l + g * a + g * b)``."""
    gf = admit_exact_fraction(g, "g")
    glf = admit_exact_fraction(g_l, "g_l")
    af = admit_exact_fraction(a, "a")
    bf = admit_exact_fraction(b, "b")
    den = glf + gf * af + gf * bf
    if den <= 0:
        raise PhysisRefusal("Denominator g_l + g * a + g * b must be strictly positive")
    return (gf * af) / den


def _latch_leaky_step_exact(
    m_s: Fraction, c: Fraction, tau: Fraction, r: Fraction, z: Fraction
) -> Fraction:
    num = m_s * z * z
    den = c + num
    target = _shrink_tau_exact(num / den, tau) if den > 0 else Fraction(0, 1)
    return (Fraction(1, 1) - r) * z + r * target


def certify_c1_positive_cone_leaky_weber_conjugacy(
    dt: object = Fraction(1, 16),
    lam: object = Fraction(2, 1),
    eps: object = Fraction(1, 8),
    bar_s: object = Fraction(1, 4),
    x: object = Fraction(3, 5),
    xv: Sequence[object] = (Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5)),
    perm: Sequence[int] = (2, 0, 3, 1),
    octave_k: int = 3,
    tau_equiv: object = Fraction(1, 100),
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_exact_positive_cone_leaky_weber_conjugacy``."""
    if isinstance(octave_k, bool) or not isinstance(octave_k, int) or octave_k < 0:
        raise PhysisRefusal("octave_k must be a non-negative integer")
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    ef = admit_exact_fraction(eps, "eps")
    bsf = admit_exact_fraction(bar_s, "bar_s")
    xf = admit_exact_fraction(x, "x")
    tf = admit_exact_fraction(tau_equiv, "tau_equiv")
    vec = admit_vector_exact(xv, "xv")
    p = admit_permutation(perm, len(vec), "perm")

    heps = ef > 0
    hs = bsf >= 0
    hx = xf >= 0
    hdt = dtf > 0
    hlam = lamf > 0
    hstab = (dtf * lamf) <= 1
    hvec_nn = all(v >= 0 for v in vec)
    htau_nn = tf >= 0

    if heps and hs and hx and hdt and hlam and hstab and hvec_nn and htau_nn:
        lhs = pos_cone_weber_step_exact(dtf, lamf, ef, bsf, Fraction(0, 1), xf)
        rhs = leaky_field_step_exact(xf, lamf * weber_norm_exact(xf, ef, bsf), dtf, lamf)
        conj_res = abs(lhs - rhs)
        motive_res = abs(weber_norm_exact(xf, ef, Fraction(0, 1)) - (xf / (xf + ef)))
        step_orig = [pos_cone_weber_step_exact(dtf, lamf, ef, bsf, tf, v) for v in vec]
        step_perm = [pos_cone_weber_step_exact(dtf, lamf, ef, bsf, tf, v) for v in perm_vec_exact(p, vec)]
        sk_res = max(abs(a - b) for a, b in zip(step_perm, perm_vec_exact(p, step_orig), strict=True))
        oct_prod = dtf * (lamf / (2 ** octave_k))
        oct_ok = (oct_prod > 0) and (oct_prod <= 1)
        holds = (conj_res == 0) and (motive_res == 0) and (sk_res == 0) and oct_ok
        conj_str = str(conj_res)
        motive_str = str(motive_res)
        sk_str = str(sk_res)
        oct_str = str(oct_prod)
    else:
        holds = False
        conj_str = "unverified_premise"
        motive_str = "unverified_premise"
        sk_str = "unverified_premise"
        oct_str = "unverified_premise"

    premises = {
        "heps": heps,
        "hs": hs,
        "hx": hx,
        "hdt": hdt,
        "hlam": hlam,
        "hstab": hstab,
        "hvec_nonneg": hvec_nn,
        "htau_nonneg": htau_nn,
    }
    summary = {
        "conjugacy_residual_exact": conj_str,
        "motive_specialization_residual_exact": motive_str,
        "sk_equivariance_residual_exact": sk_str,
        "octave_dt_lam_exact": oct_str,
        "scope_regime": "one_step_scalar_nonnegative_ray_tau_zero_synchronous",
        "excluded_generalizations": [
            "Signed negative inputs (x < 0) under single-rail nonnegative clamping",
            "Positive deadzone (tau > 0) exact equality",
            "Unconditional iterated trajectory equivalence under arbitrary signed or coupled multi-organ forcing",
            "Coupled multi-organ architectures (Gram-cubic orthogonalization, sleep/endocrine gating, asynchronous updates)",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C09-BRIDGE-CONJUGACY",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_exact_positive_cone_leaky_weber_conjugacy",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "One-step operator identity on x >= 0 at tau = 0 and r = dt*lam <= 1: posConeWeberStep "
            "equals leakyFieldStep driven by lam*weberNorm (specializing to motiveForce at bar_s = 0), "
            "commutes synchronously under S_K, and preserves octave Euler stability; does not claim "
            "signed, tau > 0, or coupled multi-organ equivalence."
        ),
    )


def certify_c1_dual_rail_cocontraction(
    eps: object = Fraction(1, 8),
    bar_s: object = Fraction(1, 4),
    xp: object = Fraction(4, 5),
    xm: object = Fraction(1, 5),
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_dual_rail_signed_weber_cocontraction_identity``."""
    ef = admit_exact_fraction(eps, "eps")
    bsf = admit_exact_fraction(bar_s, "bar_s")
    xpf = admit_exact_fraction(xp, "xp")
    xmf = admit_exact_fraction(xm, "xm")

    heps = ef > 0
    hs = bsf >= 0
    hxp = xpf >= 0
    hxm = xmf >= 0

    if heps and hs and hxp and hxm:
        diff = dual_rail_weber_diff_exact(ef, bsf, xpf, xmf)
        m = min(xpf, xmf)
        formula = (xpf - xmf) / (ef + bsf + abs(xpf - xmf) + 2 * m)
        id_res = abs(diff - formula)
        w_signed = weber_norm_exact(xpf - xmf, ef, bsf)
        iff_ok = (diff == w_signed) == (xpf == xmf or m == 0)
        damp_ok = (abs(diff) < abs(w_signed)) if (xpf != xmf and m > 0) else True
        holds = (id_res == 0) and iff_ok and damp_ok
        id_str = str(id_res)
        diff_str = str(diff)
        w_str = str(w_signed)
    else:
        holds = False
        id_str = "unverified_premise"
        diff_str = "unverified_premise"
        w_str = "unverified_premise"
        iff_ok = False
        damp_ok = False

    premises = {"heps": heps, "hs": hs, "hxp": hxp, "hxm": hxm}
    summary = {
        "identity_residual_exact": id_str,
        "dual_rail_diff_exact": diff_str,
        "signed_weber_exact": w_str,
        "exact_iff_condition_holds": iff_ok,
        "cocontraction_damping_holds": damp_ok,
        "scope_regime": "fixed_cross_shunted_dual_rail_nonnegative_pair",
        "excluded_generalizations": [
            "Single-rail nonnegative clamping on signed inputs",
            "Coupled multi-organ temporal dynamics or arbitrary nonlinear coordinate transformations",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C10-BRIDGE-DUAL-RAIL",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_dual_rail_signed_weber_cocontraction_identity",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "Fixed cross-shunted dual positive-cone rails on [0, inf)^2 satisfy "
            "F+ - F- = (x+ - x-)/(eps + bar_s + |x+ - x-| + 2*min(x+, x-)), equaling signed weberNorm "
            "iff x+ = x- or min(x+, x-) = 0 and strictly damping gain under co-contraction; scoped to "
            "this decoupled dual-rail operator rather than full coupled architectures."
        ),
    )


def certify_c1_contractive_deadzone_uniform_bound(
    lip_l: object = Fraction(1, 2),
    rate_r: object = Fraction(1, 4),
    tau: object = Fraction(1, 100),
    x0: object = Fraction(3, 4),
    z0: object = Fraction(1, 2),
    bias: object = Fraction(1, 10),
    steps: int = 24,
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_contractive_deadzone_all_time_uniform_error_bound``."""
    if isinstance(steps, bool) or not isinstance(steps, int) or steps < 1:
        raise PhysisRefusal("steps must be a positive integer")
    lf = admit_exact_fraction(lip_l, "lip_l")
    rf = admit_exact_fraction(rate_r, "rate_r")
    tf = admit_exact_fraction(tau, "tau")
    x0f = admit_exact_fraction(x0, "x0")
    z0f = admit_exact_fraction(z0, "z0")
    bf = admit_exact_fraction(bias, "bias")

    hL0 = lf >= 0
    hL1 = lf < 1
    hr0 = rf > 0
    hr1 = rf <= 1
    htau = tf >= 0

    if hL0 and hL1 and hr0 and hr1 and htau:
        q = Fraction(1, 1) - rf * (Fraction(1, 1) - lf)
        cap = tf / (Fraction(1, 1) - lf)
        init_gap = abs(x0f - z0f)
        x, z = x0f, z0f
        all_ok = True
        for t in range(steps + 1):
            bnd = (q ** t) * init_gap + cap
            if abs(x - z) > bnd:
                all_ok = False
            x = (Fraction(1, 1) - rf) * x + rf * (lf * x + bf)
            z = (Fraction(1, 1) - rf) * z + rf * _shrink_tau_exact(lf * z + bf, tf)
        final_err = str(abs(x - z))
        cap_str = str(cap)
    else:
        all_ok = False
        final_err = "unverified_premise"
        cap_str = "unverified_premise"

    premises = {"hL0": hL0, "hL1": hL1, "hr0": hr0, "hr1": hr1, "htau": htau}
    summary = {
        "steps_checked": steps,
        "uniform_cap_exact": cap_str,
        "final_error_exact": final_err,
        "all_steps_within_uniform_bound": all_ok,
        "scope_regime": "scalar_contractive_0_le_L_lt_1_all_time_uniform",
        "excluded_generalizations": [
            "Non-contractive or bistable regimes with L >= 1 (which admit only finite-horizon Gronwall bounds)",
            "Coupled multi-organ vector Jacobians without an explicit operator-norm contraction hypothesis",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C11-BRIDGE-UNIFORM-BOUND",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_contractive_deadzone_all_time_uniform_error_bound",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=all_ok,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "For a scalar L-Lipschitz operator F : R -> R with 0 <= L < 1, r in (0, 1], and tau >= 0, "
            "iterated contLeakyIter vs discLeakyIter error stays uniformly bounded for all t by "
            "(1 - r*(1 - L))^t * |x0 - z0| + tau / (1 - L) (specializing to exact iterated equality at tau = 0, x0 = z0)."
        ),
    )


def certify_c1_lipschitz_gronwall_deadzone_bound(
    lip_l: object = Fraction(2, 1),
    rate_r: object = Fraction(1, 4),
    tau: object = Fraction(1, 50),
    x0: object = Fraction(1, 2),
    z0: object = Fraction(1, 2),
    dt: object = Fraction(1, 16),
    lam: object = Fraction(2, 1),
    x_e: object = Fraction(3, 4),
    drive: object = Fraction(1, 5),
    horizon: int = 10,
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_lipschitz_finite_horizon_gronwall_deadzone_bound``."""
    if isinstance(horizon, bool) or not isinstance(horizon, int) or horizon < 1:
        raise PhysisRefusal("horizon must be a positive integer")
    lf = admit_exact_fraction(lip_l, "lip_l")
    rf = admit_exact_fraction(rate_r, "rate_r")
    tf = admit_exact_fraction(tau, "tau")
    x0f = admit_exact_fraction(x0, "x0")
    z0f = admit_exact_fraction(z0, "z0")
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    xef = admit_exact_fraction(x_e, "x_e")
    df = admit_exact_fraction(drive, "drive")

    hL = lf > 1
    hr0 = rf > 0
    hr1 = rf <= 1
    htau = tf >= 0

    if hL and hr0 and hr1 and htau:
        a = Fraction(1, 1) + rf * (lf - Fraction(1, 1))
        init_gap = abs(x0f - z0f)
        x, z = x0f, z0f
        gronwall_ok = True
        for t in range(horizon + 1):
            bnd = (a ** t) * init_gap + tf * (((a ** t) - Fraction(1, 1)) / (lf - Fraction(1, 1)))
            if abs(x - z) > bnd:
                gronwall_ok = False
            x = (Fraction(1, 1) - rf) * x + rf * (lf * x)
            z = (Fraction(1, 1) - rf) * z + rf * _shrink_tau_exact(lf * z, tf)
        s_full = (Fraction(1, 1) - dtf * lamf) * xef + dtf * df
        s_h1 = (Fraction(1, 1) - (dtf / 2) * lamf) * xef + (dtf / 2) * df
        s_h2 = (Fraction(1, 1) - (dtf / 2) * lamf) * s_h1 + (dtf / 2) * df
        h_gap = abs(s_h2 - s_full)
        h_bnd = (dtf * dtf * abs(lamf) / 4) * abs(lamf * xef - df)
        half_ok = h_gap <= h_bnd
        holds = gronwall_ok and half_ok
        err_str = str(abs(x - z))
        hgap_str = str(h_gap)
        hbnd_str = str(h_bnd)
    else:
        holds = False
        gronwall_ok = False
        half_ok = False
        err_str = "unverified_premise"
        hgap_str = "unverified_premise"
        hbnd_str = "unverified_premise"

    premises = {"hL": hL, "hr0": hr0, "hr1": hr1, "htau": htau}
    summary = {
        "horizon_checked": horizon,
        "gronwall_bound_holds": gronwall_ok,
        "half_grain_bound_holds": half_ok,
        "final_error_exact": err_str,
        "half_grain_gap_exact": hgap_str,
        "half_grain_bound_exact": hbnd_str,
        "scope_regime": "scalar_noncontractive_L_gt_1_finite_horizon_gronwall",
        "excluded_generalizations": [
            "Uniform infinite-horizon error bounds for L > 1 (the Gronwall envelope grows exponentially with horizon t)",
            "Coupled multi-organ vector systems without an explicit vector Lipschitz constant",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C12-BRIDGE-GRONWALL",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_lipschitz_finite_horizon_gronwall_deadzone_bound",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "For a scalar L-Lipschitz operator with L > 1, finite-horizon deadzone error obeys the "
            "discrete Gronwall bound (non-uniform as t -> inf) paired with the single-step quadratic "
            "Euler half-grain discrepancy bound."
        ),
    )


def certify_c1_obstruction_deadzone_vs_euler(
    dt: object = Fraction(1, 8),
    lam: object = Fraction(2, 1),
    tau: object = Fraction(1, 50),
    x1: object = Fraction(1, 200),
    x2: object = Fraction(1, 100),
    steps: int = 20,
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_deadzone_noninvertible_vs_euler_positivity``."""
    if isinstance(steps, bool) or not isinstance(steps, int) or steps < 1:
        raise PhysisRefusal("steps must be a positive integer")
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    tf = admit_exact_fraction(tau, "tau")
    x1f = admit_exact_fraction(x1, "x1")
    x2f = admit_exact_fraction(x2, "x2")

    prod = dtf * lamf
    hdtlam0 = prod > 0
    hdtlam1 = prod < 1
    hx1 = x1f > 0
    hx12 = x1f < x2f
    hx2 = x2f <= tf

    if hdtlam0 and hdtlam1 and hx1 and hx12 and hx2:
        y1, y2 = x1f, x2f
        euler_ok = True
        for _ in range(steps):
            if not (Fraction(0, 1) < y1 < y2):
                euler_ok = False
            y1 = (Fraction(1, 1) - dtf * lamf) * y1
            y2 = (Fraction(1, 1) - dtf * lamf) * y2
        strict_decay = ((Fraction(1, 1) - dtf * lamf) * x1f) < x1f
        s1 = _shrink_tau_exact(x1f, tf)
        s2 = _shrink_tau_exact(x2f, tf)
        holds = euler_ok and strict_decay and (s1 == 0) and (s2 == 0)
        y1_str = str(y1)
        y2_str = str(y2)
        s1_str = str(s1)
        s2_str = str(s2)
    else:
        holds = False
        y1_str = "unverified_premise"
        y2_str = "unverified_premise"
        s1_str = "unverified_premise"
        s2_str = "unverified_premise"

    premises = {
        "hdtlam0": hdtlam0,
        "hdtlam1": hdtlam1,
        "hx1": hx1,
        "hx12": hx12,
        "hx2": hx2,
    }
    summary = {
        "steps_checked": steps,
        "euler_final_x1_exact": y1_str,
        "euler_final_x2_exact": y2_str,
        "shrink_x1_exact": s1_str,
        "shrink_x2_exact": s2_str,
        "scope_regime": "conditional_obstruction_r_eq_1_deadzone_vs_zero_drive_euler_fixed_coordinate",
        "excluded_generalizations": [
            "Fractional relaxation rates 0 < r < 1 (which retain geometric tails per CTS_06)",
            "Arbitrary nonlinear homeomorphisms or global topological nonconjugacy across full coupled architectures",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C13-BRIDGE-OBS1-DEADZONE",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_deadzone_noninvertible_vs_euler_positivity",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "Conditional Obstruction 1 (fixed coordinate, r = 1): Zero-drive explicit Euler "
            "(0 < dt*lam < 1) stays strictly positive and injective for all finite steps while "
            "r = 1 deadzone shrinkTau collapses 0 < x1 < x2 <= tau to 0 in 1 tick; does not claim "
            "global nonlinear topological nonconjugacy."
        ),
    )


def certify_c1_obstruction_saddle_node_gap(
    m_s: object = Fraction(16, 1),
    tau: object = Fraction(1, 5),
    c_gap: object = Fraction(7, 2),
    max_ticks: int = 8,
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_saddle_node_gap_infinite_horizon_divergence``."""
    if isinstance(max_ticks, bool) or not isinstance(max_ticks, int) or max_ticks < 1:
        raise PhysisRefusal("max_ticks must be a positive integer")
    msf = admit_exact_fraction(m_s, "m_s")
    tf = admit_exact_fraction(tau, "tau")
    cf = admit_exact_fraction(c_gap, "c_gap")

    hms = msf > 0
    htau0 = tf > 0
    htau1 = tf < 1
    hc_pos = cf > 0
    hc_lt_quarter = cf < (msf / 4)

    collapse_tick: Optional[int] = None
    cont_persisted = False
    div_str = "unverified_premise"
    holds = False

    if hms and htau0 and htau1 and hc_pos and hc_lt_quarter:
        zc = Fraction(1, 2)
        zd = Fraction(1, 2)
        cont_persisted = True
        for t in range(1, max_ticks + 1):
            zc = _latch_leaky_step_exact(msf, cf, Fraction(0, 1), Fraction(1, 1), zc)
            zd = _latch_leaky_step_exact(msf, cf, tf, Fraction(1, 1), zd)
            if zc < Fraction(1, 2):
                cont_persisted = False
            if zd == 0:
                collapse_tick = t
                break
        div = abs(zc - zd)
        div_str = str(div)
        holds = cont_persisted and (collapse_tick is not None) and (div >= Fraction(1, 2))

    premises = {
        "hms": hms,
        "htau0": htau0,
        "htau1": htau1,
        "hc_pos": hc_pos,
        "hc_lt_ms_quarter": hc_lt_quarter,
        "h_witness_collapses_in_gap": collapse_tick is not None,
    }
    summary = {
        "m_s_exact": str(msf),
        "tau_exact": str(tf),
        "c_gap_exact": str(cf),
        "collapse_tick": collapse_tick,
        "cont_persisted_ge_half": cont_persisted,
        "divergence_at_collapse_exact": div_str,
        "scope_regime": "conditional_obstruction_unadjusted_quadratic_latch_saddle_node_gap",
        "excluded_generalizations": [
            "Parameter-remapped or compensated loads outside c in (c*(m_s, tau), m_s / 4)",
            "Arbitrary nonlinear homeomorphisms or global topological nonconjugacy across full coupled architectures",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C14-BRIDGE-OBS2-SADDLE-GAP",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_saddle_node_gap_infinite_horizon_divergence",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "Conditional Obstruction 2 (unadjusted quadratic latch at fixed m_s, c): Inside the "
            "saddle-node gap c in (c*(m_s, tau), m_s/4), tau = 0 persists at >= 1/2 for all t while "
            "tau > 0, r = 1 collapses to exact 0 in finite time, yielding >= 1/2 divergence; refutes "
            "uniform infinite-horizon tau -> 0 continuity at fixed c rather than arbitrary coordinate conjugacy."
        ),
    )


def certify_c1_obstruction_integer_quantization_gap(
    g: object = CANONICAL_G,
    g_l: object = CANONICAL_GL,
    z: object = Fraction(4, 5),
    m_max: int = 16,
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_native_integer_multiplicity_quantization_gap``."""
    if isinstance(m_max, bool) or not isinstance(m_max, int):
        raise PhysisRefusal("m_max must be an integer")
    gf = admit_exact_fraction(g, "g")
    glf = admit_exact_fraction(g_l, "g_l")
    zf = admit_exact_fraction(z, "z")

    hg = gf > 0
    hgL = glf > 0
    hz = zf > 0
    hM = m_max >= 1

    if hg and hgL and hz and hM:
        lb = (gf * zf * glf) / (2 * (glf + gf * m_max * zf) ** 2)
        target = monomial_response_exact(gf, glf, Fraction(1, 2), zf)
        min_gap = min(
            abs(target - monomial_response_exact(gf, glf, Fraction(m, 1), zf))
            for m in range(m_max + 1)
        )
        holds = (lb > 0) and (min_gap >= lb)
        lb_str = str(lb)
        mg_str = str(min_gap)
    else:
        holds = False
        lb_str = "unverified_premise"
        mg_str = "unverified_premise"

    premises = {"hg": hg, "hgL": hgL, "hz": hz, "hM": hM}
    summary = {
        "m_max": m_max,
        "theoretical_lower_bound_exact": lb_str,
        "observed_min_gap_exact": mg_str,
        "scope_regime": "conditional_obstruction_single_edge_bounded_integer_multiplicity_fixed_g_gL",
        "excluded_generalizations": [
            "Rescaled conductance ratios g / g_L or multi-node rational circuit approximations",
            "Arbitrary nonlinear homeomorphisms or global topological nonconjugacy across full coupled architectures",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C15-BRIDGE-OBS3-QUANTIZATION",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_native_integer_multiplicity_quantization_gap",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "Conditional Obstruction 3 (single-edge fixed g, g_L, z): Midpoint continuous weight "
            "w = 1/2 maintains a uniform positive response gap >= g*z*gL / (2*(gL + g*M_max*z)^2) "
            "from every single-edge integer multiplicity m in {0, ..., M_max}; does not preclude "
            "conductance rescaling or multi-node rational encodings."
        ),
    )


def certify_c1_obstruction_zerosum_cfl_async(
    z_vec: Sequence[object] = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
    dt: object = Fraction(3, 2),
    lam: object = Fraction(1, 1),
    x0: object = Fraction(4, 5),
    rate_r: object = Fraction(1, 2),
    target: object = Fraction(0, 1),
    g: object = CANONICAL_G,
    g_l: object = CANONICAL_GL,
    z0: object = Fraction(4, 5),
) -> Dict[str, object]:
    """Certify ``Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_single_rail_zerosum_and_async_gauss_seidel_asymmetry``."""
    zv = admit_vector_exact(z_vec, "z_vec")
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    x0f = admit_exact_fraction(x0, "x0")
    rf = admit_exact_fraction(rate_r, "rate_r")
    tgf = admit_exact_fraction(target, "target")
    gf = admit_exact_fraction(g, "g")
    glf = admit_exact_fraction(g_l, "g_l")
    z0f = admit_exact_fraction(z0, "z0")

    hz_nn = all(v >= 0 for v in zv)
    hz_sum = sum(zv, Fraction(0, 1)) == 0
    prod = dtf * lamf
    hcfl_gt1 = prod > 1
    hcfl_lt2 = prod < 2
    hx0 = x0f > 0
    hr0 = rf > 0
    hr1 = rf <= 1
    htarget = tgf >= 0
    hg = gf > 0
    hgL = glf > 0
    hg_le = gf <= glf
    hz0 = z0f > 0

    all_prem = (
        hz_nn and hz_sum and hcfl_gt1 and hcfl_lt2 and hx0
        and hr0 and hr1 and htarget and hg and hgL and hg_le and hz0
    )
    if all_prem:
        all_zero = all(v == 0 for v in zv)
        euler_flip = (Fraction(1, 1) - dtf * lamf) * x0f
        pos_step = (Fraction(1, 1) - rf) * x0f + rf * tgf
        y_sync = mutual_shunt_target_exact(gf, glf, z0f, z0f)
        y_gs2 = mutual_shunt_target_exact(gf, glf, z0f, y_sync)
        holds = (
            all_zero
            and (-x0f < euler_flip < 0)
            and (pos_step >= 0)
            and (y_sync < y_gs2)
        )
        flip_str = str(euler_flip)
        pos_str = str(pos_step)
        ys_str = str(y_sync)
        yg_str = str(y_gs2)
        gap_str = str(y_gs2 - y_sync)
    else:
        holds = False
        flip_str = "unverified_premise"
        pos_str = "unverified_premise"
        ys_str = "unverified_premise"
        yg_str = "unverified_premise"
        gap_str = "unverified_premise"

    premises = {
        "hz_nn": hz_nn,
        "hz_sum": hz_sum,
        "hcfl_gt1": hcfl_gt1,
        "hcfl_lt2": hcfl_lt2,
        "hx0": hx0,
        "hr0": hr0,
        "hr1": hr1,
        "htarget": htarget,
        "hg": hg,
        "hgL": hgL,
        "hg_le": hg_le,
        "hz0": hz0,
    }
    summary = {
        "stiff_euler_step_exact": flip_str,
        "positive_cone_step_exact": pos_str,
        "mutual_shunt_sync_exact": ys_str,
        "mutual_shunt_gauss_seidel_node2_exact": yg_str,
        "s2_asymmetry_gap_exact": gap_str,
        "scope_regime": "conditional_obstruction_fixed_single_rail_stiff_cfl_and_gauss_seidel_scheduling",
        "excluded_generalizations": [
            "Dual-rail opponent representations of zero-sum signed competition",
            "Synchronous parallel updates (which preserve S_2 symmetry)",
            "Arbitrary nonlinear homeomorphisms or global topological nonconjugacy across full coupled architectures",
        ],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C16-BRIDGE-OBS45-ASYNC",
        theorem_fqn="Physis.Bridge.ContinuousDiscreteCorrespondence.C1_obstruction_single_rail_zerosum_and_async_gauss_seidel_asymmetry",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "Conditional Obstructions 4-5 (representation & scheduling): In fixed nonnegative "
            "single-rail coordinates, sum z_i = 0 implies z = 0; stiff Euler CFL (1, 2) flips "
            "polarity while convex positive-cone rates stay nonnegative; sequential Gauss-Seidel "
            "strictly breaks S_2 symmetry on a symmetric 2-node mutual shunt (0 < g <= g_L) relative "
            "to synchronous evaluation."
        ),
    )


def run_bridge_certificates() -> List[Dict[str, object]]:
    """Run all 8 exact-Fraction Semantic C14 v3 certificates for ``Physis.Bridge.ContinuousDiscreteCorrespondence``."""
    return [
        certify_c1_positive_cone_leaky_weber_conjugacy(),
        certify_c1_dual_rail_cocontraction(),
        certify_c1_contractive_deadzone_uniform_bound(),
        certify_c1_lipschitz_gronwall_deadzone_bound(),
        certify_c1_obstruction_deadzone_vs_euler(),
        certify_c1_obstruction_saddle_node_gap(),
        certify_c1_obstruction_integer_quantization_gap(),
        certify_c1_obstruction_zerosum_cfl_async(),
    ]
