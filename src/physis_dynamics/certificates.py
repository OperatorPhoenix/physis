"""Semantic C14 v3 exact rational certificates bound 1-to-1 to compiled primary ``Physis.*`` theorems.

Every certificate dynamically discharges every formal Lean hypothesis from the actual inputs
(zero hardcoded ``True`` premises) and refuses to certify when any premise fails.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Dict, List, Sequence

from .developmental import (
    AdapterSpec,
    MindSpec,
    PhysisRefusal,
    admit_exact_fraction,
    admit_nonneg_fraction,
    admit_permutation,
    admit_positive_fraction,
    admit_vector_exact,
    euler_cauchy_contraction_check,
    leaky_field_step_exact,
    perm_vec_exact,
    sleep_distill_step_exact,
    verify_d1_d6_contract,
    weber_norm_exact,
)
from .discrete_modal import (
    CANONICAL_G,
    CANONICAL_GL,
    CANONICAL_TAU,
    ByrnesResidualAssessor,
    ModalControllerConfig,
    PositiveConeModalController,
    _shrink_tau_exact,
    bounded_table_fetch_dw,
    demorgan_silence_gate_exact,
    guarded_table_dispatch,
)
from .epistemic import classify_claim_tier

SCHEMA_VERSION = "open-library-semantic-c14/v3"


def _canonical_json(obj: object) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def _seal_receipt(
    *,
    certificate_id: str,
    theorem_fqn: str,
    interpretation_tier: str,
    premises: Dict[str, bool],
    holds: bool,
    summary: Dict[str, object],
    verdict_fields: Dict[str, object],
    claim_text: str,
    package_name: str = "physis-dynamics",
) -> Dict[str, object]:
    if not premises:
        raise PhysisRefusal("Cannot seal certificate with empty premises dictionary")
    all_premises = all(bool(v) for v in premises.values())
    effective_holds = bool(holds and all_premises)
    applicability = "certified" if effective_holds else "refuted"
    body: Dict[str, object] = {
        "schema_version": SCHEMA_VERSION,
        "package": package_name,
        "certificate_id": certificate_id,
        "theorem_fqn": theorem_fqn,
        "theorem_applicability": {
            "theorem_fqn": theorem_fqn,
            "interpretation_tier": interpretation_tier,
            "applicability_status": applicability,
            "premises_verified": all_premises,
            "premises": {str(k): bool(v) for k, v in premises.items()},
        },
        "epistemic_firewall": classify_claim_tier(1, claim_text),
        "holds": effective_holds,
        "summary": dict(summary),
        "verdict": {
            "certificate_status": "exact_certified" if effective_holds else "bounded_incomplete",
            "emitted": dict(verdict_fields),
        },
    }
    digest = hashlib.sha256(_canonical_json(body).encode("utf-8")).hexdigest()
    body["receipt_sha256"] = digest
    return body


def verify_physis_receipt_integrity(receipt: Dict[str, object]) -> bool:
    """Verify SHA-256 integrity, schema version, and exact verdict-vs-summary consistency."""
    if not isinstance(receipt, dict):
        raise PhysisRefusal("Receipt must be a dict")
    if receipt.get("schema_version") != SCHEMA_VERSION:
        raise PhysisRefusal(f"Unexpected schema_version: {receipt.get('schema_version')!r}")
    given_hash = receipt.get("receipt_sha256")
    if not isinstance(given_hash, str) or len(given_hash) != 64:
        raise PhysisRefusal("Missing or malformed receipt_sha256")
    unsigned = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    expected_hash = hashlib.sha256(_canonical_json(unsigned).encode("utf-8")).hexdigest()
    if given_hash != expected_hash:
        raise PhysisRefusal("Receipt SHA-256 mismatch (tampered receipt refused)")
    ta = receipt.get("theorem_applicability")
    summary = receipt.get("summary")
    verdict = receipt.get("verdict")
    if not isinstance(ta, dict) or not isinstance(summary, dict) or not isinstance(verdict, dict):
        raise PhysisRefusal("Malformed receipt structure")
    emitted = verdict.get("emitted")
    if not isinstance(emitted, dict):
        raise PhysisRefusal("Missing verdict.emitted dict")
    for key, val in emitted.items():
        if key in summary and summary[key] != val:
            raise PhysisRefusal(f"Evidence fidelity mismatch on '{key}': {val!r} != {summary[key]!r}")
    if type(receipt.get("holds")) is not bool:
        raise PhysisRefusal("holds field must be an explicit bool")
    if ta.get("theorem_fqn") != receipt.get("theorem_fqn"):
        raise PhysisRefusal("theorem_applicability.theorem_fqn mismatch with top-level theorem_fqn")
    premises = ta.get("premises")
    if not isinstance(premises, dict) or not premises:
        raise PhysisRefusal("Missing premises dictionary")
    for pk, pv in premises.items():
        if type(pv) is not bool:
            raise PhysisRefusal(f"Premise '{pk}' must be bool, got {type(pv).__name__}")
    all_p = all(premises.values())
    if type(ta.get("premises_verified")) is not bool or ta.get("premises_verified") != all_p:
        raise PhysisRefusal("premises_verified inconsistent with premises booleans")
    if receipt["holds"] is True and not all_p:
        raise PhysisRefusal("holds=True refused when premises are unverified")
    expected_ok = bool(receipt["holds"] and all_p)
    expected_app = "certified" if expected_ok else "refuted"
    if ta.get("applicability_status") != expected_app:
        raise PhysisRefusal(
            f"Contradictory applicability_status {ta.get('applicability_status')!r}, expected {expected_app!r}"
        )
    expected_cert = "exact_certified" if expected_ok else "bounded_incomplete"
    if verdict.get("certificate_status") != expected_cert:
        raise PhysisRefusal(
            f"Contradictory certificate_status {verdict.get('certificate_status')!r}, expected {expected_cert!r}"
        )
    return True


# ---------------------------------------------------------------------------
# D2 / D3 / D4 Split Continuous Developmental Certificates
# ---------------------------------------------------------------------------


def certify_d2_leaky_field_box(
    dt: object,
    lam: object,
    box_bound: object,
    x: object,
    drive: object,
) -> Dict[str, object]:
    """Certify ``Physis.Developmental.leakyFieldStep_mem_Icc`` checking all 5 Lean hypotheses."""
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    bf = admit_exact_fraction(box_bound, "box_bound")
    xf = admit_exact_fraction(x, "x")
    df = admit_exact_fraction(drive, "drive")

    hdt0 = dtf >= 0
    hlam0 = lamf >= 0
    hdt1 = (dtf * lamf) <= 1
    hx = abs(xf) <= bf
    hdrive = abs(df) <= lamf * bf
    x_next = (Fraction(1, 1) - dtf * lamf) * xf + dtf * df
    post_in_box = abs(x_next) <= bf
    premises = {
        "hdt0": hdt0,
        "hlam0": hlam0,
        "hdt1": hdt1,
        "hx": hx,
        "hdrive": hdrive,
    }
    summary = {
        "dt_exact": str(dtf),
        "lam_exact": str(lamf),
        "box_bound_exact": str(bf),
        "x_next_exact": str(x_next),
        "post_in_box": post_in_box,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C01A-D2-LEAKY-BOX",
        theorem_fqn="Physis.Developmental.leakyFieldStep_mem_Icc",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=post_in_box,
        summary=summary,
        verdict_fields=summary,
        claim_text="Exact leakyFieldStep preserves |x_next| <= B when all five Lean hypotheses hold.",
    )


def certify_d3_euler_cauchy_contraction(
    dt: object,
    lam: object,
    x: object,
    drive: object,
) -> Dict[str, object]:
    """Certify ``Physis.Developmental.leakyFieldStep_half_grain_bound`` in exact Fraction arithmetic.

    The theorem verdict ``holds`` checks the exact single-step Lean bound
    ``|two_half_steps(dt/2) - one_step(dt)| <= (dt^2 * |lam| / 4) * |lam * x - drive|``
    for any valid ``dt > 0, lam > 0, dt * lam <= 1`` (including stiff boundary regimes such as
    ``lam = 16, dt = 1/16`` or ``lam = 17, dt = 1/32``). The horizon-1 ``G = 16 -> 32 -> 64``
    check is reported separately as an auxiliary small-step diagnostic.
    """
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    xf = admit_exact_fraction(x, "x")
    df = admit_exact_fraction(drive, "drive")

    hdt_pos = dtf > 0
    hlam_pos = lamf > 0
    hdt_lam_le_one = (dtf * lamf) <= 1

    # Direct half-grain exact identity & bound from Lean theorem leakyFieldStep_half_grain_bound
    half_dt = dtf / 2
    s_full = (Fraction(1, 1) - dtf * lamf) * xf + dtf * df
    s_half1 = (Fraction(1, 1) - half_dt * lamf) * xf + half_dt * df
    s_half2 = (Fraction(1, 1) - half_dt * lamf) * s_half1 + half_dt * df
    half_gap = abs(s_half2 - s_full)
    theo_bound = (dtf * dtf * abs(lamf) / 4) * abs(lamf * xf - df)
    bound_holds = half_gap <= theo_bound

    # Optional horizon-1 multi-grain diagnostic (strictly separate from single-step Lean theorem holds)
    g_ok: Optional[bool] = None
    ratio_str = "not_applicable_horizon1_g16"
    if hlam_pos and lamf <= 16:
        c = euler_cauchy_contraction_check(xf, df, lamf)
        g_ok = bool(c["holds"])
        ratio_str = str(c["contraction_ratio_exact"])

    premises = {
        "h_dt_pos": hdt_pos,
        "h_lam_pos": hlam_pos,
        "h_dt_lam_le_one": hdt_lam_le_one,
    }
    summary = {
        "half_grain_gap_exact": str(half_gap),
        "theoretical_bound_exact": str(theo_bound),
        "half_grain_bound_holds": bound_holds,
        "g16_32_64_diagnostic_holds": g_ok,
        "g16_32_64_diagnostic_ratio_exact": ratio_str,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C01B-D3-CAUCHY",
        theorem_fqn="Physis.Developmental.leakyFieldStep_half_grain_bound",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=bool(bound_holds),
        summary=summary,
        verdict_fields=summary,
        claim_text="Single-step half-grain leakyFieldStep discrepancy satisfies the exact quadratic dt^2*|lam|/4 bound.",
    )


def certify_d4_sk_leaky_field_equivariance(
    dt: object,
    lam: object,
    x_vec: Sequence[object],
    drive_vec: Sequence[object],
    perm: Sequence[int],
) -> Dict[str, object]:
    """Certify ``Physis.Developmental.permVec_leakyFieldStep_equivariant`` in exact Fraction."""
    dtf = admit_exact_fraction(dt, "dt")
    lamf = admit_exact_fraction(lam, "lam")
    xv = admit_vector_exact(x_vec, "x_vec")
    dv = admit_vector_exact(drive_vec, "drive_vec", expected_len=len(xv))
    p = admit_permutation(perm, len(xv), "perm")

    h_nonneg_dt = dtf >= 0
    h_nonneg_lam = lamf >= 0
    h_cfl = (dtf * lamf) <= 1

    step_orig = [(Fraction(1, 1) - dtf * lamf) * xv[i] + dtf * dv[i] for i in range(len(xv))]
    px = perm_vec_exact(p, xv)
    pd = perm_vec_exact(p, dv)
    step_of_perm = [(Fraction(1, 1) - dtf * lamf) * px[i] + dtf * pd[i] for i in range(len(xv))]
    perm_of_step = perm_vec_exact(p, step_orig)
    residual = max(abs(a - b) for a, b in zip(step_of_perm, perm_of_step, strict=True))

    premises = {
        "h_nonneg_dt": h_nonneg_dt,
        "h_nonneg_lam": h_nonneg_lam,
        "h_dt_lam_le_one": h_cfl,
        "h_valid_perm_bijection": sorted(p) == list(range(len(xv))),
    }
    summary = {
        "n_channels": len(xv),
        "max_equivariance_residual_exact": str(residual),
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C01C-D4-LEAKY-EQUIV",
        theorem_fqn="Physis.Developmental.permVec_leakyFieldStep_equivariant",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=(residual == 0),
        summary=summary,
        verdict_fields=summary,
        claim_text="Channelwise leakyFieldStep commutes identically (residual = 0) under any S_K permutation.",
    )


def certify_d1_d6_invariant_box(
    mind: MindSpec,
    initial_state: Sequence[object],
    drive_vec: Sequence[object],
    perm: Sequence[int],
) -> Dict[str, object]:
    """Composite D1-D6 certificate backed by dynamically evaluated D2/D3/D4 checks (zero hardcoded True)."""
    res = verify_d1_d6_contract(mind, initial_state, drive_vec, perm)
    d2_ch0 = certify_d2_leaky_field_box(mind.dt, mind.lam, mind.box_bound, initial_state[0], drive_vec[0])
    d3 = certify_d3_euler_cauchy_contraction(mind.dt, mind.lam, initial_state[0], drive_vec[0])
    d4 = certify_d4_sk_leaky_field_equivariance(mind.dt, mind.lam, initial_state, drive_vec, perm)
    premises = {
        "h_d1_d6_structural": bool(res["structural"]["d1_closed_species_ok"] and res["structural"]["d6_world_blind_core"]),
        "h_init_in_box": bool(res["init_in_box"]),
        "h_drive_bounded": bool(res["drive_premise_holds"]),
        "h_d2_box_certified": bool(d2_ch0["holds"]),
        "h_d3_cauchy_certified": bool(d3["holds"]),
        "h_d4_sk_equiv_certified": bool(d4["holds"]),
    }
    summary = {
        "post_in_box": bool(res["post_in_box"]),
        "sk_commutation_residual_exact": res["sk_commutation_residual_exact"],
        "contraction_ratio_exact": res["cauchy"]["contraction_ratio_exact"],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C01-D1-D6-BOX",
        theorem_fqn="Physis.Developmental.leakyFieldStep_mem_Icc",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=bool(res["holds"]),
        summary=summary,
        verdict_fields=summary,
        claim_text="MindSpec leaky field dynamics preserve the declared exact Fraction invariant box under D1-D6.",
    )


# ---------------------------------------------------------------------------
# Weber Confinement, Simultaneous Scaling & Explicit 7-Obligation PL1-PL7 Audit
# ---------------------------------------------------------------------------


def certify_sk_channel_symmetry(
    vec: Sequence[object],
    perm: Sequence[int],
    eps: object = Fraction(1, 16),
    bar_s: object = Fraction(1, 4),
) -> Dict[str, object]:
    """Certify ``Physis.Developmental.permVec_weberNorm_equivariant`` in exact Fraction."""
    v = admit_vector_exact(vec, "vec")
    p = admit_permutation(perm, len(v), "perm")
    ef = admit_exact_fraction(eps, "eps")
    bf = admit_exact_fraction(bar_s, "bar_s")

    h_eps_pos = ef > 0
    h_bar_s_nonneg = bf >= 0
    h_valid_perm = sorted(p) == list(range(len(v)))

    if h_eps_pos and h_bar_s_nonneg:
        norm_then_perm = perm_vec_exact(p, [weber_norm_exact(x, ef, bf) for x in v])
        perm_then_norm = [weber_norm_exact(x, ef, bf) for x in perm_vec_exact(p, v)]
        max_diff = max(abs(a - b) for a, b in zip(norm_then_perm, perm_then_norm, strict=True))
        holds = max_diff == 0
        res_str = str(max_diff)
    else:
        holds = False
        res_str = "unverified_premise"

    summary = {"n_channels": len(v), "max_equivariance_residual_exact": res_str}
    return _seal_receipt(
        certificate_id="PHYSIS-C02-SK-WEBER-EQUIV",
        theorem_fqn="Physis.Developmental.permVec_weberNorm_equivariant",
        interpretation_tier="algebraic_identity",
        premises={
            "h_valid_perm": h_valid_perm,
            "h_eps_pos": h_eps_pos,
            "h_bar_s_nonneg": h_bar_s_nonneg,
        },
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text="Channelwise Naka-Rushton Weber normalization commutes identically under S_K permutations.",
    )


def certify_weber_pointwise_confinement(
    x: object,
    eps: object = Fraction(1, 16),
    bar_s: object = Fraction(1, 4),
) -> Dict[str, object]:
    """Proposition 1: Certify pointwise ``|weberNorm(eps, bar_s, x)| < 1`` (``weberNorm_abs_lt_one``)."""
    xf = admit_exact_fraction(x, "x")
    ef = admit_exact_fraction(eps, "eps")
    bf = admit_exact_fraction(bar_s, "bar_s")
    heps = ef > 0
    hs = bf >= 0
    if heps and hs:
        val = weber_norm_exact(xf, ef, bf)
        strictly_lt_one = abs(val) < 1
        val_str = str(val)
        abs_str = str(abs(val))
    else:
        strictly_lt_one = False
        val_str = "undefined_invalid_denominator_premise"
        abs_str = "undefined_invalid_denominator_premise"
    summary = {
        "x_exact": str(xf),
        "eps_exact": str(ef),
        "bar_s_exact": str(bf),
        "weber_value_exact": val_str,
        "weber_abs_exact": abs_str,
        "strictly_lt_one": strictly_lt_one,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C04A-WEBER-POINTWISE",
        theorem_fqn="Physis.Developmental.weberNorm_abs_lt_one",
        interpretation_tier="algebraic_identity",
        premises={"heps": heps, "hs": hs},
        holds=strictly_lt_one,
        summary=summary,
        verdict_fields=summary,
        claim_text="Pointwise Naka-Rushton Weber output satisfies |x / (eps + bar_s + |x|)| < 1 whenever eps > 0 and bar_s >= 0.",
    )


def certify_weber_finite_sweep_confinement(
    adapter: AdapterSpec,
    scales: Sequence[object],
    required_min_ratio: object = Fraction(400, 1),
) -> Dict[str, object]:
    """Proposition 2: Certify finite-sweep Weber confinement over explicitly checked ``max/min >= required_min_ratio``.

    Refutes single-scale sweeps (e.g. ``scales=[1]`` -> ``sample_count=1``, ``scale_ratio="1"``,
    ``h_min_two_samples=False``, ``h_required_scale_ratio=False``, ``holds=False``) and any sweep
    whose dynamic range falls short of ``required_min_ratio``.
    """
    if not isinstance(adapter, AdapterSpec):
        raise PhysisRefusal("adapter must be an AdapterSpec instance")
    ef = admit_exact_fraction(adapter.eps, "adapter.eps")
    bf = admit_exact_fraction(adapter.bar_s, "adapter.bar_s")
    req_ratio = admit_positive_fraction(required_min_ratio, "required_min_ratio")
    sc_vec = admit_vector_exact(scales, "scales")

    h_eps_pos = ef > 0
    h_bar_s_nonneg = bf >= 0
    h_all_scales_positive = all(s > 0 for s in sc_vec)
    sample_count = len(sc_vec)
    h_min_two_samples = sample_count >= 2

    if h_all_scales_positive:
        min_sc = min(sc_vec)
        max_sc = max(sc_vec)
        scale_ratio = max_sc / min_sc
        h_required_scale_ratio = scale_ratio >= req_ratio
    else:
        min_sc = min(sc_vec)
        max_sc = max(sc_vec)
        scale_ratio = Fraction(0, 1)
        h_required_scale_ratio = False

    max_abs = Fraction(0, 1)
    all_lt_one = False
    if h_eps_pos and h_bar_s_nonneg and h_all_scales_positive:
        base_pattern = [
            Fraction(i + 1, 2) if i % 2 == 0 else Fraction(-(i + 1), 2)
            for i in range(adapter.n_sensors)
        ]
        all_lt_one = True
        for sc in sc_vec:
            normed = adapter.normalize_sensors([sc * v for v in base_pattern])
            for nv in normed:
                if abs(nv) >= 1:
                    all_lt_one = False
                if abs(nv) > max_abs:
                    max_abs = abs(nv)

    premises = {
        "h_eps_pos": h_eps_pos,
        "h_bar_s_nonneg": h_bar_s_nonneg,
        "h_all_scales_positive": h_all_scales_positive,
        "h_min_two_samples": h_min_two_samples,
        "h_required_scale_ratio": h_required_scale_ratio,
    }
    summary = {
        "sample_count": sample_count,
        "min_scale_exact": str(min_sc),
        "max_scale_exact": str(max_sc),
        "scale_ratio_exact": str(scale_ratio),
        "required_min_ratio_exact": str(req_ratio),
        "max_weber_abs_exact": str(max_abs),
        "strictly_lt_one": all_lt_one,
    }
    claim = (
        f"Finite Weber sweep across {sample_count} positive scales (ratio {scale_ratio} >= {req_ratio}) "
        "remains strictly inside (-1, 1)."
        if (h_min_two_samples and h_required_scale_ratio and all_lt_one)
        else (
            f"Finite Weber sweep refuted: sample_count={sample_count}, scale_ratio={scale_ratio} "
            f"(required >= {req_ratio})."
        )
    )
    return _seal_receipt(
        certificate_id="PHYSIS-C04B-WEBER-FINITE-SWEEP",
        theorem_fqn="Physis.Developmental.weberNorm_abs_lt_one",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=all_lt_one,
        summary=summary,
        verdict_fields=summary,
        claim_text=claim,
    )


def certify_weber_asymptotic_simultaneous_scaling(
    x: object,
    eps: object,
    bar_s: object,
    scales: Sequence[object],
) -> Dict[str, object]:
    """Proposition 3: Certify ``Physis.Developmental.weberNorm_asymptotic_scale_free``.

    Matches the exact Lean formal statement: scales BOTH signal ``c * x`` AND background
    ``c * bar_s`` simultaneously across strictly increasing positive ``c`` (``len >= 2``),
    checking ``|weberNorm(eps, c*bar_s, c*x) - x/(bar_s + |x|)| <= eps / (c * (bar_s + |x|))``
    and strict monotonic decay of the exact residual toward the asymptotic limit ``x / (bar_s + |x|)``.
    """
    xf = admit_exact_fraction(x, "x")
    ef = admit_exact_fraction(eps, "eps")
    bf = admit_exact_fraction(bar_s, "bar_s")
    sc_vec = admit_vector_exact(scales, "scales")

    h_x_nonzero = xf != 0
    h_eps_pos = ef > 0
    h_bar_s_nonneg = bf >= 0
    h_all_scales_positive = all(c > 0 for c in sc_vec)
    h_min_two_scales = len(sc_vec) >= 2
    h_scales_strictly_increasing = h_min_two_scales and all(
        sc_vec[i] < sc_vec[i + 1] for i in range(len(sc_vec) - 1)
    )

    residuals: List[Fraction] = []
    bounds: List[Fraction] = []
    all_bounds_hold = False
    strictly_decreasing = False
    limit_str = "undefined"

    if h_x_nonzero and h_eps_pos and h_bar_s_nonneg and h_all_scales_positive:
        limit_val = xf / (bf + abs(xf))
        limit_str = str(limit_val)
        all_bounds_hold = True
        for c in sc_vec:
            # Simultaneous scaling of BOTH signal (c * x) and background (c * bar_s)
            val_c = weber_norm_exact(c * xf, ef, c * bf)
            res_c = abs(val_c - limit_val)
            bnd_c = ef / (c * (bf + abs(xf)))
            residuals.append(res_c)
            bounds.append(bnd_c)
            if res_c > bnd_c:
                all_bounds_hold = False
        strictly_decreasing = h_scales_strictly_increasing and all(
            residuals[i + 1] < residuals[i] for i in range(len(residuals) - 1)
        )

    premises = {
        "h_x_nonzero": h_x_nonzero,
        "h_eps_pos": h_eps_pos,
        "h_bar_s_nonneg": h_bar_s_nonneg,
        "h_all_scales_positive": h_all_scales_positive,
        "h_min_two_scales": h_min_two_scales,
        "h_scales_strictly_increasing": h_scales_strictly_increasing,
    }
    summary = {
        "scaling_mode": "simultaneous_signal_and_background",
        "asymptotic_limit_exact": limit_str,
        "scales_exact": [str(c) for c in sc_vec],
        "residuals_exact": [str(r) for r in residuals],
        "theorem_bounds_exact": [str(b) for b in bounds],
        "all_theorem_bounds_hold": all_bounds_hold,
        "residual_strictly_decreasing": strictly_decreasing,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C04C-WEBER-ASYMPTOTIC-SIMULTANEOUS",
        theorem_fqn="Physis.Developmental.weberNorm_asymptotic_scale_free",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=bool(all_bounds_hold and strictly_decreasing),
        summary=summary,
        verdict_fields=summary,
        claim_text=(
            "Under simultaneous scaling (c*x, c*bar_s), |weberNorm(eps, c*bar_s, c*x) - x/(bar_s+|x|)| "
            "<= eps/(c*(bar_s+|x|)) and strictly decreases as c grows."
        ),
    )


def audit_pl1_pl7_contract_obligations(
    mind: MindSpec,
    adapter: AdapterSpec,
    scales: Sequence[object],
    required_min_ratio: object = Fraction(400, 1),
) -> Dict[str, object]:
    """Explicit 7-obligation PL1..PL7 contract audit separating discharged proofs from structural declarations.

    Never claims all of PL1-PL7 from Weber confinement alone: each obligation PL1..PL7 is evaluated
    and reported individually with its exact discharge status.
    """
    if not isinstance(mind, MindSpec) or not isinstance(adapter, AdapterSpec):
        raise PhysisRefusal("Expected MindSpec and AdapterSpec instances")

    # Evaluate PL1..PL7 individually (never failing silently)
    pl1_ok = (admit_exact_fraction(mind.max_gain, "max_gain") <= 16) and (not mind.has_fuzzy_max_min)
    dtf = admit_exact_fraction(mind.dt, "dt")
    lamf = admit_exact_fraction(mind.lam, "lam")
    lsf = admit_exact_fraction(mind.lam_sleep, "lam_sleep")
    kbf = admit_exact_fraction(mind.kb, "kb")
    ef = admit_exact_fraction(adapter.eps, "adapter.eps")
    bf = admit_exact_fraction(adapter.bar_s, "adapter.bar_s")
    pl2_ok = bool(
        (0 < dtf < 1)
        and (lamf > 0)
        and (dtf * lamf <= 1)
        and (dtf * lsf <= 1)
        and (kbf > 0)
        and (ef > 0)
        and (bf >= 0)
    )

    pl3_receipt = certify_weber_finite_sweep_confinement(adapter, scales, required_min_ratio=required_min_ratio)
    pl3_ok = bool(pl3_receipt["holds"])

    # PL4: verify S_K equivariance for BOTH leakyFieldStep and weberNorm
    perm = list(range(1, adapter.n_sensors)) + [0]
    x_sample = [Fraction(i + 1, 4) for i in range(adapter.n_sensors)]
    d_sample = [Fraction((-1) ** i, 8) for i in range(adapter.n_sensors)]
    pl4_weber = certify_sk_channel_symmetry(x_sample, perm, adapter.eps, adapter.bar_s)
    pl4_leaky = certify_d4_sk_leaky_field_equivariance(mind.dt, mind.lam, x_sample, d_sample, perm)
    pl4_ok = bool(pl4_weber["holds"] and pl4_leaky["holds"])

    pl5_ok = not mind.has_step_counter
    pl6_ok = bool(mind.all_states_causally_reachable)
    pl7_ok = not mind.has_world_stencil

    obligations: Dict[str, Dict[str, object]] = {
        "PL1": {
            "name": "Closed 7-species Lipschitz grammar (max_gain <= 16, no fuzzy max/min)",
            "kind": "structural_declaration",
            "passed": pl1_ok,
        },
        "PL2": {
            "name": "Positive-floor denominators & exact CFL stability pins",
            "kind": "formally_discharged",
            "passed": pl2_ok,
        },
        "PL3": {
            "name": "Finite-sweep Weber confinement meeting required_min_ratio",
            "kind": "formally_discharged",
            "passed": pl3_ok,
            "receipt_id": pl3_receipt["certificate_id"],
            "receipt_sha256": pl3_receipt["receipt_sha256"],
        },
        "PL4": {
            "name": "Exact Fraction(0) S_K equivariance (weberNorm & leakyFieldStep)",
            "kind": "formally_discharged",
            "passed": pl4_ok,
            "weber_receipt_sha256": pl4_weber["receipt_sha256"],
            "leaky_receipt_sha256": pl4_leaky["receipt_sha256"],
        },
        "PL5": {
            "name": "Endogenous continuous time (zero step-counter clock scripts)",
            "kind": "structural_declaration",
            "passed": pl5_ok,
        },
        "PL6": {
            "name": "100% causal reachability to motor/homeostatic sinks (zero zombie states)",
            "kind": "structural_declaration",
            "passed": pl6_ok,
        },
        "PL7": {
            "name": "World-blind Core MindSpec (zero peripheral d4_stencil_ode leaks)",
            "kind": "structural_declaration",
            "passed": pl7_ok,
        },
    }
    failed = [k for k, v in obligations.items() if not v["passed"]]
    discharged = [k for k, v in obligations.items() if v["passed"] and v["kind"] == "formally_discharged"]
    declared = [k for k, v in obligations.items() if v["passed"] and v["kind"] == "structural_declaration"]
    return {
        "schema_version": "physis-pl1-pl7-audit/v1",
        "numbering_scope": (
            "Runtime MindSpec/AdapterSpec structural and formal checks (D1-D6 + Weber + S_K); "
            "distinct from the 7-section Lean theorem suite Physis.Developmental.PhysicalLawContract (§1-§7)."
        ),
        "all_obligations_passed": len(failed) == 0,
        "pl1_pl7_not_certified_from_weber_alone": True,
        "formally_discharged_obligations": discharged,
        "structural_declaration_obligations": declared,
        "failed_obligations": failed,
        "obligations": obligations,
    }


# ---------------------------------------------------------------------------
# Sleep Distillation, Anti-Coffin (DLB_02), De Morgan Silence (DLB_01), VCD_06, Byrnes
# ---------------------------------------------------------------------------


def certify_weber_norm_and_sleep_distillation(
    w_slow: object,
    w_fast: object,
    dt: object,
    lam_s: object,
    gate_sleep: object,
    bound: object = Fraction(1, 1),
) -> Dict[str, object]:
    """Certify ``Physis.Developmental.sleepDistillStep_mem_Icc`` checking all 7 Lean hypotheses dynamically."""
    ws = admit_exact_fraction(w_slow, "w_slow")
    wf = admit_exact_fraction(w_fast, "w_fast")
    dtf = admit_exact_fraction(dt, "dt")
    lf = admit_exact_fraction(lam_s, "lam_s")
    gf = admit_exact_fraction(gate_sleep, "gate_sleep")
    B = admit_exact_fraction(bound, "bound")

    hdt = dtf >= 0
    hlam = lf >= 0
    hstab = (dtf * lf) <= 1
    hg0 = gf >= 0
    hg1 = gf <= 1
    alpha = dtf * lf * gf
    h_alpha = (Fraction(0, 1) <= alpha) and (alpha <= Fraction(1, 1))
    hs = (-B <= ws) and (ws <= B)
    hf = (-B <= wf) and (wf <= B)

    nxt = (Fraction(1, 1) - alpha) * ws + alpha * wf
    post_in_bounds = (-B <= nxt) and (nxt <= B)

    premises = {
        "hdt": hdt,
        "hlam": hlam,
        "hstab": hstab,
        "hg0": hg0,
        "hg1": hg1,
        "h_alpha_in_unit_interval": h_alpha,
        "hs": hs,
        "hf": hf,
    }
    summary = {
        "w_slow_next_exact": str(nxt),
        "alpha_exact": str(alpha),
        "post_in_bounds": post_in_bounds,
        "bound_exact": str(B),
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C03-SLEEP-DISTILL",
        theorem_fqn="Physis.Developmental.sleepDistillStep_mem_Icc",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=post_in_bounds,
        summary=summary,
        verdict_fields=summary,
        claim_text="Two-timescale sleep distillation preserves [-B, B] when all Lean stability and interval hypotheses hold.",
    )


def certify_anti_coffin_loop_breaker(
    n_channels: int = 7,
    z_id: object = Fraction(4, 5),
    z_cof: object = Fraction(4, 5),
    m2: int = 8,
    mc: int = 64,
    theta_hold: object = Fraction(3, 5),
    eps_flush: object = Fraction(1, 5),
) -> Dict[str, object]:
    """Certify ``DLB_02_de_morgan_conjunctive_anticoffin_preserves_k_minus_1_latches_without_peer_erosion``.

    Explicitly discharges EVERY Lean rational hypothesis (``hg``, ``hgL``, ``htau``, ``hhold_pos``,
    ``hid``, ``hcof``, ``hhold``, ``hflush``) AND verifies the multi-channel controller simulation.
    """
    if isinstance(n_channels, bool) or not isinstance(n_channels, int) or n_channels < 2:
        raise PhysisRefusal("n_channels must be an integer >= 2")
    if isinstance(m2, bool) or not isinstance(m2, int) or m2 < 0:
        raise PhysisRefusal("m2 must be a non-negative integer")
    if isinstance(mc, bool) or not isinstance(mc, int) or mc < 0:
        raise PhysisRefusal("mc must be a non-negative integer")

    zid = admit_exact_fraction(z_id, "z_id")
    zcof = admit_exact_fraction(z_cof, "z_cof")
    th = admit_exact_fraction(theta_hold, "theta_hold")
    ef = admit_exact_fraction(eps_flush, "eps_flush")
    g, gL, tau = CANONICAL_G, CANONICAL_GL, CANONICAL_TAU

    # Exact DLB_02 Lean rational hypotheses
    hg = g > 0
    hgL = gL > 0
    htau = tau >= 0
    hhold_pos = th > 0
    hid = zid >= 0
    hcof = zcof >= 0

    num = g * m2 * zid * zid
    y_partial = num / (gL + num)
    y_coffin = num / (gL + num + g * mc * zcof * zcof)
    hhold = (th + tau) <= y_partial
    hflush = y_coffin < ef
    step_partial = _shrink_tau_exact(y_partial, tau)
    step_coffin = _shrink_tau_exact(y_coffin, tau)
    dlb02_concl = (th <= step_partial) and (step_coffin < ef)

    # Multi-channel K-1 hold + K-of-K flush simulation
    ctrl = PositiveConeModalController(ModalControllerConfig(n_channels=n_channels))
    ctrl.deep_id[0] = Fraction(3, 4)
    premature_flush = False
    for ch in range(1, n_channels - 1):
        step = ctrl.apply_step(ch, u_loss=Fraction(7, 25), delta_v=Fraction(0, 1), modal_overlay=True)
        if step["flushed_coffin"]:
            premature_flush = True
    blocked_before_k = sum(1 for b in ctrl.blocked_mask() if b)
    final_step = ctrl.apply_step(n_channels - 1, u_loss=Fraction(7, 25), delta_v=Fraction(0, 1), modal_overlay=True)
    flushed_at_k = bool(final_step["flushed_coffin"])
    deep_preserved = ctrl.deep_id[0] == Fraction(3, 4)
    free_after_flush = len(final_step["free_channels"])
    sim_ok = (
        (not premature_flush)
        and (blocked_before_k == n_channels - 1)
        and flushed_at_k
        and deep_preserved
        and (free_after_flush == n_channels - 1)
    )

    premises = {
        "hg": hg,
        "hgL": hgL,
        "htau": htau,
        "hhold_pos": hhold_pos,
        "hid": hid,
        "hcof": hcof,
        "hhold": hhold,
        "hflush": hflush,
    }
    summary = {
        "n_channels": n_channels,
        "step_partial_exact": str(step_partial),
        "step_coffin_exact": str(step_coffin),
        "blocked_before_k": blocked_before_k,
        "premature_flush": premature_flush,
        "flushed_at_k": flushed_at_k,
        "deep_id_preserved": deep_preserved,
        "free_after_flush": free_after_flush,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C05-ANTI-COFFIN",
        theorem_fqn="Physis.Discrete.DemonLoopBreakersAndOverlayFlagger.DLB_02_de_morgan_conjunctive_anticoffin_preserves_k_minus_1_latches_without_peer_erosion",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=bool(dlb02_concl and sim_ok),
        summary=summary,
        verdict_fields=summary,
        claim_text="De Morgan conjunctive anti-coffin discharges DLB_02 hold/flush bounds and flushes K-of-K coffins while sparing NREM deep_id.",
    )


def certify_demorgan_silence_gate(
    u_loss_punished: object = Fraction(7, 25),
    delta_v: object = Fraction(4, 5),
    z_lp: object = Fraction(4, 5),
    mr: int = 8,
    ml: int = 8,
    theta_leak: object = Fraction(1, 5),
    theta_rel: object = Fraction(1, 2),
) -> Dict[str, object]:
    """Certify ``DLB_01_de_morgan_numerator_silence_gate_eliminates_punished_transition_relief_leak``.

    Explicitly discharges EVERY Lean rational hypothesis of ``DLB_01`` (``hleak``, ``hquench``,
    ``hfire``, positivity/non-negativity) alongside the 2-stage De Morgan silence gate.
    """
    ul = admit_exact_fraction(u_loss_punished, "u_loss_punished")
    dv = admit_exact_fraction(delta_v, "delta_v")
    zlp = admit_exact_fraction(z_lp, "z_lp")
    tl = admit_exact_fraction(theta_leak, "theta_leak")
    tr = admit_exact_fraction(theta_rel, "theta_rel")
    if isinstance(mr, bool) or not isinstance(mr, int) or mr < 0:
        raise PhysisRefusal("mr must be a non-negative integer")
    if isinstance(ml, bool) or not isinstance(ml, int) or ml < 0:
        raise PhysisRefusal("ml must be a non-negative integer")

    punished = demorgan_silence_gate_exact(ul, dv)
    quiet = demorgan_silence_gate_exact(Fraction(0, 1), dv)
    z_lq_lo = Fraction(punished["loss_quiet2_exact"])
    z_lq_hi = Fraction(quiet["loss_quiet2_exact"])
    g, gL = CANONICAL_G, CANONICAL_GL
    tau_dlb = Fraction(1, 1024)

    # Exact DLB_01 three-way rational comparison
    prod_dv = zlp * dv * dv
    y_denom = (g * mr * prod_dv) / (gL + g * (mr * prod_dv + ml * ul * ul))
    prod_lo = zlp * z_lq_lo * dv
    y_num_pun = (g * mr * prod_lo) / (gL + g * mr * prod_lo)
    prod_hi = zlp * z_lq_hi * dv
    y_num_pop = (g * mr * prod_hi) / (gL + g * mr * prod_hi)

    hleak = (tl + tau_dlb) <= y_denom
    hquench = y_num_pun <= tau_dlb
    hfire = (tr + tau_dlb) <= y_num_pop

    step_denom = _shrink_tau_exact(y_denom, tau_dlb)
    step_num_pun = _shrink_tau_exact(y_num_pun, tau_dlb)
    step_num_pop = _shrink_tau_exact(y_num_pop, tau_dlb)
    dlb01_concl = (tl <= step_denom) and (step_num_pun == 0) and (tr <= step_num_pop)

    premises = {
        "hg": g > 0,
        "hgL": gL > 0,
        "htau": tau_dlb >= 0,
        "hleak_pos": tl > 0,
        "hrel_pos": tr > 0,
        "hlp": zlp >= 0,
        "hdv": dv >= 0,
        "hln": ul >= 0,
        "hlq_lo": z_lq_lo >= 0,
        "hlq_hi": z_lq_hi >= 0,
        "hleak": hleak,
        "hquench": hquench,
        "hfire": hfire,
    }
    summary = {
        "denom_leak_step_exact": str(step_denom),
        "num_punished_step_exact": str(step_num_pun),
        "num_quiet_pop_step_exact": str(step_num_pop),
        "punished_dv_clean_exact": punished["dv_clean_exact"],
        "quiet_dv_clean_exact": quiet["dv_clean_exact"],
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C06-DEMORGAN-SILENCE",
        theorem_fqn="Physis.Discrete.DemonLoopBreakersAndOverlayFlagger.DLB_01_de_morgan_numerator_silence_gate_eliminates_punished_transition_relief_leak",
        interpretation_tier="structural_invariance_law",
        premises=premises,
        holds=bool(dlb01_concl and punished["silenced_exact_zero"] and quiet["passed_visual_reset"]),
        summary=summary,
        verdict_fields=summary,
        claim_text="Numerator De Morgan silence gate discharges DLB_01: exact 0 under punishment vs active relief on quiet pop.",
    )


def certify_vcd06_bounded_table_dispatch(
    k_bound: int,
    table: Sequence[int],
    base: int,
) -> Dict[str, object]:
    """Certify ``Physis.Discrete.DelayedMemoryVCMSBridge.guarded_dispatch`` checking all hypotheses."""
    if isinstance(k_bound, bool) or not isinstance(k_bound, int) or k_bound < 0:
        raise PhysisRefusal("k_bound must be a non-negative integer")
    if isinstance(base, bool) or not isinstance(base, int) or base < 0:
        raise PhysisRefusal("base must be a non-negative integer")

    h_k_le_64 = k_bound <= 64
    tlist = list(table)
    h_table_len_ok = (base + 2 * k_bound) <= len(tlist)
    h_table_bytes_valid = all(
        (not isinstance(b, bool)) and isinstance(b, int) and (0 <= b <= 255) for b in tlist
    )

    all_entry_match = False
    all_outside_wall = False
    if h_k_le_64 and h_table_len_ok and h_table_bytes_valid:
        all_entry_match = True
        all_outside_wall = True
        for idx in range(k_bound + 2):
            res = guarded_table_dispatch(
                k_bound,
                tlist,
                base,
                idx,
                jump=lambda target, s: ("JUMP", target, s),
                wall=lambda s: ("WALL", s),
                state=idx,
            )
            if idx < k_bound:
                expected = ("JUMP", bounded_table_fetch_dw(tlist, base + 2 * idx), idx)
                if res != expected:
                    all_entry_match = False
            else:
                if res != ("WALL", idx):
                    all_outside_wall = False

    premises = {
        "h_k_le_64": h_k_le_64,
        "h_table_len_ok": h_table_len_ok,
        "h_table_bytes_valid": h_table_bytes_valid,
    }
    summary = {
        "k_bound": k_bound,
        "base": base,
        "checked_indices": k_bound + 2,
        "all_entry_match": all_entry_match,
        "all_outside_wall": all_outside_wall,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C07-VCD06-BRIDGE",
        theorem_fqn="Physis.Discrete.DelayedMemoryVCMSBridge.guarded_dispatch",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=bool(all_entry_match and all_outside_wall),
        summary=summary,
        verdict_fields=summary,
        claim_text="Prefix-guarded little-endian table dispatch matches exact bounded multiplexer semantics for K <= 64.",
    )


def certify_byrnes_residual_assessor(
    proposals: Sequence[object],
    predicted_values: Sequence[object],
    somatic_deficit: object,
    perm: Sequence[int],
    eps: object = Fraction(1, 16),
) -> Dict[str, object]:
    """Certify ``Physis.Developmental.permVec_byrnesResidualAssessor_equivariant`` + (-1, 1) bound."""
    p_vec = admit_vector_exact(proposals, "proposals")
    v_vec = admit_vector_exact(predicted_values, "predicted_values", expected_len=len(p_vec))
    p = admit_permutation(perm, len(p_vec), "perm")
    ef = admit_exact_fraction(eps, "eps")
    df = admit_exact_fraction(somatic_deficit, "somatic_deficit")

    h_eps_pos = ef > 0
    h_deficit_nonneg = df >= 0
    h_valid_perm = sorted(p) == list(range(len(p_vec)))

    if h_eps_pos and h_deficit_nonneg:
        assessor = ByrnesResidualAssessor(len(p_vec), eps=ef)
        out1 = assessor.assess(p_vec, v_vec, df)
        out2 = assessor.assess(perm_vec_exact(p, p_vec), perm_vec_exact(p, v_vec), df)
        p_out1 = perm_vec_exact(p, out1)
        max_diff = max(abs(a - b) for a, b in zip(out2, p_out1, strict=True))
        all_bounded = all(abs(x) < 1 for x in out1)
        res_str = str(max_diff)
        holds = (max_diff == 0) and all_bounded
    else:
        all_bounded = False
        res_str = "unverified_premise"
        holds = False

    premises = {
        "h_eps_pos": h_eps_pos,
        "h_deficit_nonneg": h_deficit_nonneg,
        "h_valid_perm": h_valid_perm,
    }
    summary = {
        "n_proposals": len(p_vec),
        "max_equivariance_residual_exact": res_str,
        "all_strictly_lt_one": all_bounded,
    }
    return _seal_receipt(
        certificate_id="PHYSIS-C08-BYRNES-ASSESSOR",
        theorem_fqn="Physis.Developmental.permVec_byrnesResidualAssessor_equivariant",
        interpretation_tier="algebraic_identity",
        premises=premises,
        holds=holds,
        summary=summary,
        verdict_fields=summary,
        claim_text="ByrnesResidualAssessor commutes identically under S_K permutations and stays strictly in (-1, 1).",
    )


def run_all_certificates() -> Dict[str, object]:
    """Run and integrity-verify all canonical PHYSIS Semantic C14 v3 certificates + PL1-PL7 audit."""
    mind = MindSpec(
        d_lat=4,
        d_act=4,
        dt=Fraction(1, 16),
        lam=Fraction(1, 2),
        box_bound=Fraction(1, 1),
        kb=Fraction(1, 4),
        lam_sleep=Fraction(1, 4),
    )
    adapter = AdapterSpec(eps=Fraction(1, 16), bar_s=Fraction(1, 4), n_sensors=4, n_actuators=4)
    table = [i % 256 for i in range(64)]
    scales_400x = (Fraction(1, 20), Fraction(1, 1), Fraction(20, 1))
    receipts: List[Dict[str, object]] = [
        certify_d2_leaky_field_box(Fraction(1, 16), Fraction(1, 2), Fraction(1, 1), Fraction(1, 2), Fraction(1, 4)),
        certify_d3_euler_cauchy_contraction(Fraction(1, 16), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4)),
        certify_d4_sk_leaky_field_equivariance(
            Fraction(1, 16),
            Fraction(1, 2),
            [Fraction(1, 2), Fraction(-1, 4), Fraction(1, 8), Fraction(0, 1)],
            [Fraction(1, 4), Fraction(-1, 8), Fraction(1, 16), Fraction(0, 1)],
            [2, 0, 3, 1],
        ),
        certify_d1_d6_invariant_box(
            mind,
            [Fraction(1, 2), Fraction(-1, 4), Fraction(1, 8), Fraction(0, 1)],
            [Fraction(1, 4), Fraction(-1, 8), Fraction(1, 16), Fraction(0, 1)],
            [2, 0, 3, 1],
        ),
        certify_sk_channel_symmetry(
            [Fraction(3, 1), Fraction(-1, 2), Fraction(7, 4), Fraction(0, 1)],
            [3, 1, 0, 2],
        ),
        certify_weber_pointwise_confinement(Fraction(7, 2), Fraction(1, 16), Fraction(1, 4)),
        certify_weber_finite_sweep_confinement(adapter, scales_400x, required_min_ratio=Fraction(400, 1)),
        certify_weber_asymptotic_simultaneous_scaling(
            Fraction(3, 2), Fraction(1, 16), Fraction(1, 4), (Fraction(1, 2), Fraction(2, 1), Fraction(10, 1))
        ),
        certify_weber_norm_and_sleep_distillation(
            Fraction(1, 2), Fraction(-3, 4), Fraction(1, 8), Fraction(1, 2), Fraction(1, 1)
        ),
        certify_anti_coffin_loop_breaker(7),
        certify_demorgan_silence_gate(),
        certify_vcd06_bounded_table_dispatch(8, table, 4),
        certify_byrnes_residual_assessor(
            [Fraction(1, 2), Fraction(1, 4), Fraction(3, 4), Fraction(1, 8)],
            [Fraction(1, 4), Fraction(-1, 4), Fraction(1, 2), Fraction(0, 1)],
            Fraction(1, 8),
            [1, 3, 0, 2],
        ),
    ]
    from .bridge import run_bridge_certificates

    receipts.extend(run_bridge_certificates())
    for r in receipts:
        verify_physis_receipt_integrity(r)
    pl_audit = audit_pl1_pl7_contract_obligations(mind, adapter, scales_400x, required_min_ratio=Fraction(400, 1))
    return {
        "package": "physis-dynamics",
        "all_certified": all(bool(r["holds"]) for r in receipts) and bool(pl_audit["all_obligations_passed"]),
        "certificate_count": len(receipts),
        "receipts": receipts,
        "pl1_pl7_audit": pl_audit,
    }
