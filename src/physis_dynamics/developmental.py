"""Continuous developmental physics operators and atomic D1-D6 contract verifiers.

All certifying checks execute in exact ``fractions.Fraction`` / dyadic arithmetic with strict
dimensional and type admission (refusing ``bool``, ``NaN``, ``Inf``, ``str``, empty or ragged
inputs fail-closed) and zero rational-denominator truncation.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence

import numpy as np


class PhysisRefusal(ValueError):
    """Fail-closed typed refusal raised on invalid inputs, contract violations, or tamper."""


def admit_exact_fraction(value: object, name: str = "value") -> Fraction:
    """Convert a finite non-boolean numeric scalar to an exact ``Fraction`` (zero approximation)."""
    if isinstance(value, (bool, np.bool_)):
        raise PhysisRefusal(f"{name}: boolean values are forbidden in exact numeric contracts")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, np.integer)):
        return Fraction(int(value), 1)
    if isinstance(value, (float, np.floating)):
        fv = float(value)
        if not math.isfinite(fv):
            raise PhysisRefusal(f"{name}: non-finite float ({fv!r}) refused fail-closed")
        return Fraction(*fv.as_integer_ratio())
    raise PhysisRefusal(f"{name}: unsupported scalar type {type(value).__name__}")


def admit_positive_fraction(value: object, name: str = "value") -> Fraction:
    """Require a strictly positive exact ``Fraction``."""
    f = admit_exact_fraction(value, name=name)
    if f <= 0:
        raise PhysisRefusal(f"{name}: must be strictly positive, got {f}")
    return f


def admit_nonneg_fraction(value: object, name: str = "value") -> Fraction:
    """Require a non-negative exact ``Fraction``."""
    f = admit_exact_fraction(value, name=name)
    if f < 0:
        raise PhysisRefusal(f"{name}: must be non-negative, got {f}")
    return f


def admit_vector_exact(vec: object, name: str = "vector", expected_len: int | None = None) -> List[Fraction]:
    """Strictly admit a non-empty 1D numeric sequence as exact ``Fraction`` entries."""
    if isinstance(vec, (str, bytes, dict, bool, np.bool_)):
        raise PhysisRefusal(f"{name}: expected 1D numeric sequence, got {type(vec).__name__}")
    if isinstance(vec, np.ndarray):
        if vec.ndim != 1:
            raise PhysisRefusal(f"{name}: expected 1D array, got shape {vec.shape}")
        if vec.dtype == np.bool_:
            raise PhysisRefusal(f"{name}: boolean ndarray refused fail-closed")
        items = list(vec)
    elif isinstance(vec, (list, tuple)):
        items = list(vec)
    else:
        raise PhysisRefusal(f"{name}: expected list, tuple, or 1D ndarray, got {type(vec).__name__}")
    if not items:
        raise PhysisRefusal(f"{name}: empty vector refused fail-closed")
    if expected_len is not None and len(items) != expected_len:
        raise PhysisRefusal(f"{name}: expected length {expected_len}, got {len(items)}")
    return [admit_exact_fraction(x, name=f"{name}[{i}]") for i, x in enumerate(items)]


def admit_permutation(perm: object, n: int, name: str = "perm") -> List[int]:
    """Validate a bijection on ``0..n-1`` with strict non-bool integer admission."""
    if isinstance(perm, (str, bytes, dict, bool, np.bool_)):
        raise PhysisRefusal(f"{name}: expected sequence of ints, got {type(perm).__name__}")
    if isinstance(perm, np.ndarray):
        if perm.ndim != 1 or perm.dtype == np.bool_:
            raise PhysisRefusal(f"{name}: invalid ndarray for permutation")
        raw = list(perm)
    elif isinstance(perm, (list, tuple)):
        raw = list(perm)
    else:
        raise PhysisRefusal(f"{name}: expected sequence of ints")
    if len(raw) != n:
        raise PhysisRefusal(f"{name}: expected length {n}, got {len(raw)}")
    out: List[int] = []
    for i, idx in enumerate(raw):
        if isinstance(idx, (bool, np.bool_)) or not isinstance(idx, (int, np.integer)):
            raise PhysisRefusal(f"{name}[{i}]: non-integer permutation entry {idx!r}")
        out.append(int(idx))
    if sorted(out) != list(range(n)):
        raise PhysisRefusal(f"{name}: not a valid bijection on 0..{n - 1}")
    return out


def weber_norm_exact(x: object, eps: object, bar_s: object) -> Fraction:
    """Exact Naka-Rushton Weber normalization ``x / (eps + bar_s + |x|)`` in ``(-1, 1)``."""
    xf = admit_exact_fraction(x, "x")
    ef = admit_positive_fraction(eps, "eps")
    bf = admit_nonneg_fraction(bar_s, "bar_s")
    return xf / (ef + bf + abs(xf))


def leaky_field_step_exact(
    x: object, drive: object, dt: object, lam: object
) -> Fraction:
    """Exact ``field_ode`` step ``x^+ = (1 - dt * lam) * x + dt * drive``."""
    xf = admit_exact_fraction(x, "x")
    df = admit_exact_fraction(drive, "drive")
    dtf = admit_nonneg_fraction(dt, "dt")
    lamf = admit_nonneg_fraction(lam, "lam")
    if dtf * lamf > 1:
        raise PhysisRefusal(f"UNSTABLE-PIN: dt * lam = {dtf * lamf} > 1")
    return (Fraction(1, 1) - dtf * lamf) * xf + dtf * df


def hebbian_decay_step_exact(
    w: object, outer_drive: object, dt: object, lam: object
) -> Fraction:
    """Exact ``synapse_ode`` leaky Hebbian step ``w^+ = (1 - dt * lam) * w + dt * outer_drive``."""
    return leaky_field_step_exact(w, outer_drive, dt, lam)


def sleep_distill_step_exact(
    w_slow: object, w_fast: object, dt: object, lam_s: object, gate_sleep: object
) -> Fraction:
    """Exact two-timescale sleep distillation ``(1 - dt * lam_s * g) * w_s + dt * lam_s * g * w_f``."""
    ws = admit_exact_fraction(w_slow, "w_slow")
    wf = admit_exact_fraction(w_fast, "w_fast")
    dtf = admit_nonneg_fraction(dt, "dt")
    lf = admit_nonneg_fraction(lam_s, "lam_s")
    gf = admit_nonneg_fraction(gate_sleep, "gate_sleep")
    if gf > 1:
        raise PhysisRefusal(f"gate_sleep must lie in [0, 1], got {gf}")
    if dtf * lf > 1:
        raise PhysisRefusal(f"UNSTABLE-PIN: dt * lam_s = {dtf * lf} > 1")
    alpha = dtf * lf * gf
    return (Fraction(1, 1) - alpha) * ws + alpha * wf


def homeostatic_stock_step_exact(
    b: object, cost: object, pay: object, outflow: object, dt: object, kb: object
) -> Fraction:
    """Exact ``homeostatic_ode`` step ``b^+ = b - dt * (b / (b + kb)) * cost + pay - outflow``."""
    bf = admit_nonneg_fraction(b, "b")
    cf = admit_nonneg_fraction(cost, "cost")
    pf = admit_nonneg_fraction(pay, "pay")
    of = admit_nonneg_fraction(outflow, "outflow")
    dtf = admit_positive_fraction(dt, "dt")
    kbf = admit_positive_fraction(kb, "kb")
    motive = bf / (bf + kbf)
    return bf - dtf * motive * cf + pf - of


def d4_isotropic_stencil_step_exact(
    grid: object, dt: object, lam: object, kappa: object
) -> List[List[Fraction]]:
    """Exact periodic 2D 4-neighbor isotropic stencil step ``u^+ = (1 - dt*lam)*u + dt*kappa*(sum_nn - 4u)``."""
    if isinstance(grid, np.ndarray):
        if grid.ndim != 2 or grid.dtype == np.bool_:
            raise PhysisRefusal("grid must be a 2D non-boolean numeric array")
        rows_raw = [list(r) for r in grid]
    elif isinstance(grid, (list, tuple)) and grid and all(isinstance(r, (list, tuple)) for r in grid):
        rows_raw = [list(r) for r in grid]
    else:
        raise PhysisRefusal("grid must be a non-empty 2D numeric matrix")
    h = len(rows_raw)
    w = len(rows_raw[0])
    if w == 0 or any(len(r) != w for r in rows_raw):
        raise PhysisRefusal("grid must be rectangular and non-empty")
    gmat = [
        [admit_exact_fraction(rows_raw[r][c], f"grid[{r}][{c}]") for c in range(w)]
        for r in range(h)
    ]
    dtf = admit_positive_fraction(dt, "dt")
    lamf = admit_nonneg_fraction(lam, "lam")
    kf = admit_nonneg_fraction(kappa, "kappa")
    if dtf * (lamf + 4 * kf) > 1:
        raise PhysisRefusal(
            f"UNSTABLE-PIN: dt * (lam + 4*kappa) = {dtf * (lamf + 4 * kf)} > 1"
        )
    out: List[List[Fraction]] = []
    for r in range(h):
        row_out: List[Fraction] = []
        for c in range(w):
            u = gmat[r][c]
            nn = (
                gmat[(r - 1) % h][c]
                + gmat[(r + 1) % h][c]
                + gmat[r][(c - 1) % w]
                + gmat[r][(c + 1) % w]
            )
            nxt = (Fraction(1, 1) - dtf * lamf) * u + dtf * kf * (nn - 4 * u)
            row_out.append(nxt)
        out.append(row_out)
    return out


def perm_vec_exact(perm: Sequence[int], vec: Sequence[object]) -> List[Fraction]:
    """Apply channel permutation ``perm`` to exact vector ``vec``: ``(P v)[i] = v[perm[i]]``."""
    v = admit_vector_exact(vec, "vec")
    p = admit_permutation(perm, len(v), "perm")
    return [v[p[i]] for i in range(len(v))]


def euler_cauchy_contraction_check(
    x0: object, drive: object, lam: object, horizon: object = Fraction(1, 1)
) -> Dict[str, object]:
    """Check ``D3`` Euler Cauchy grain contraction across ``G = 16, 32, 64`` in exact ``Fraction``."""
    x0f = admit_exact_fraction(x0, "x0")
    df = admit_exact_fraction(drive, "drive")
    lamf = admit_positive_fraction(lam, "lam")
    hf = admit_positive_fraction(horizon, "horizon")

    def run_grain(steps: int) -> Fraction:
        dt = hf / steps
        if dt * lamf > 1:
            raise PhysisRefusal(f"Grain {steps} violates dt * lam <= 1")
        x = x0f
        for _ in range(steps):
            x = (Fraction(1, 1) - dt * lamf) * x + dt * df
        return x

    s16 = run_grain(16)
    s32 = run_grain(32)
    s64 = run_grain(64)
    d1 = abs(s32 - s16)
    d2 = abs(s64 - s32)
    holds = d2 <= Fraction(3, 5) * d1
    return {
        "holds": holds,
        "s16_exact": str(s16),
        "s32_exact": str(s32),
        "s64_exact": str(s64),
        "delta_2G_G_exact": str(d1),
        "delta_4G_2G_exact": str(d2),
        "contraction_ratio_exact": str(d2 / d1) if d1 > 0 else "0",
    }


@dataclass(frozen=True)
class MindSpec:
    """World-blind Core Mind specification (D6: zero external grid dimensions or wire IDs)."""

    d_lat: int
    d_act: int
    dt: Fraction
    lam: Fraction
    box_bound: Fraction
    kb: Fraction
    lam_sleep: Fraction
    max_gain: Fraction = Fraction(16, 1)
    has_world_stencil: bool = False
    has_step_counter: bool = False
    has_fuzzy_max_min: bool = False
    all_states_causally_reachable: bool = True

    def validate(self) -> Dict[str, object]:
        """Validate ``D1-D6`` structural invariants atomically."""
        if isinstance(self.d_lat, bool) or self.d_lat < 1:
            raise PhysisRefusal("d_lat must be a positive integer")
        if isinstance(self.d_act, bool) or self.d_act < 2:
            raise PhysisRefusal("d_act must be an integer >= 2")
        dtf = admit_positive_fraction(self.dt, "dt")
        lamf = admit_positive_fraction(self.lam, "lam")
        bf = admit_positive_fraction(self.box_bound, "box_bound")
        kbf = admit_positive_fraction(self.kb, "kb")
        lsf = admit_positive_fraction(self.lam_sleep, "lam_sleep")
        mgf = admit_positive_fraction(self.max_gain, "max_gain")
        if dtf >= 1:
            raise PhysisRefusal("D2 UNSTABLE-PIN: dt must lie in (0, 1)")
        if dtf * lamf > 1:
            raise PhysisRefusal("D2 UNSTABLE-PIN: dt * lam > 1")
        if dtf * lsf > 1:
            raise PhysisRefusal("D2 UNSTABLE-PIN: dt * lam_sleep > 1")
        if mgf > 16:
            raise PhysisRefusal("D1 GAIN-SPOOF: max_gain exceeds 16")
        if self.has_world_stencil:
            raise PhysisRefusal("D6 WORLD-LEAK: Core MindSpec cannot declare peripheral d4_stencil_ode")
        if self.has_step_counter:
            raise PhysisRefusal("D3 CLOCK-SCRIPT: step counters are forbidden in continuous dynamics")
        if self.has_fuzzy_max_min:
            raise PhysisRefusal("D1 NOT-DYNAMICS: fuzzy binary max/min combinators are forbidden")
        if not self.all_states_causally_reachable:
            raise PhysisRefusal("D5 ZOMBIE-STATE: unreachable internal state detected")
        return {
            "d1_closed_species_ok": True,
            "d2_pins_ok": True,
            "d3_no_clock_script": True,
            "d5_zero_zombie_states": True,
            "d6_world_blind_core": True,
            "dt_exact": str(dtf),
            "lam_exact": str(lamf),
            "box_bound_exact": str(bf),
            "kb_exact": str(kbf),
        }


@dataclass(frozen=True)
class AdapterSpec:
    """Hot-swappable peripheral Naka-Rushton Weber transducer decoupling MindSpec from world scale."""

    eps: Fraction = Fraction(1, 16)
    bar_s: Fraction = Fraction(1, 4)
    n_sensors: int = 4
    n_actuators: int = 4

    def normalize_sensors(self, raw_sensors: Sequence[object]) -> List[Fraction]:
        vec = admit_vector_exact(raw_sensors, "raw_sensors", expected_len=self.n_sensors)
        return [weber_norm_exact(v, self.eps, self.bar_s) for v in vec]


def verify_d1_d6_contract(
    mind: MindSpec,
    initial_state: Sequence[object],
    drive_vec: Sequence[object],
    perm: Sequence[int],
) -> Dict[str, object]:
    """Run atomic D1-D6 verification: pins, inductive box, Cauchy contraction, and S_K symmetry."""
    if not isinstance(mind, MindSpec):
        raise PhysisRefusal("mind must be a MindSpec instance")
    meta = mind.validate()
    x = admit_vector_exact(initial_state, "initial_state", expected_len=mind.d_act)
    d = admit_vector_exact(drive_vec, "drive_vec", expected_len=mind.d_act)
    p = admit_permutation(perm, mind.d_act, "perm")
    B = admit_positive_fraction(mind.box_bound, "box_bound")

    init_in_box = all(abs(xi) <= B for xi in x)
    drive_premise = all(abs(di) <= mind.lam * B for di in d)
    if not init_in_box:
        raise PhysisRefusal("D2 BOX-ESCAPE: initial_state outside declared invariant_box")
    if not drive_premise:
        raise PhysisRefusal("D2 BOX-ESCAPE: |drive_i| exceeds lam * B inductive premise")

    x_next = [leaky_field_step_exact(x[i], d[i], mind.dt, mind.lam) for i in range(mind.d_act)]
    post_in_box = all(abs(xi) <= B for xi in x_next)

    px = perm_vec_exact(p, x)
    pd = perm_vec_exact(p, d)
    step_of_perm = [leaky_field_step_exact(px[i], pd[i], mind.dt, mind.lam) for i in range(mind.d_act)]
    perm_of_step = perm_vec_exact(p, x_next)
    sym_residual = max(abs(a - b) for a, b in zip(step_of_perm, perm_of_step, strict=True))

    cauchy = euler_cauchy_contraction_check(x[0], d[0], mind.lam)

    holds = bool(init_in_box and drive_premise and post_in_box and sym_residual == 0 and cauchy["holds"])
    return {
        "holds": holds,
        "structural": meta,
        "init_in_box": init_in_box,
        "drive_premise_holds": drive_premise,
        "post_in_box": post_in_box,
        "sk_commutation_residual_exact": str(sym_residual),
        "cauchy": cauchy,
        "x_next_exact": [str(v) for v in x_next],
    }
