"""Positive-cone discrete embodied modal dynamics, anti-coffin loop breakers, and VCD_06 bridge.

Built directly atop upstream ``arche-dynamics`` (>=0.1.3) and ``theia-dynamics`` (>=0.1.3)
using ``import theia_dynamics as theia`` for 100% PyPI collision immunity.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Dict, List, Sequence

import arche_dynamics
import numpy as np
import theia_dynamics as theia

from .developmental import (
    PhysisRefusal,
    admit_nonneg_fraction,
    admit_positive_fraction,
    admit_vector_exact,
)

CANONICAL_G = Fraction(11, 32)
CANONICAL_GL = Fraction(1, 2)
CANONICAL_TAU = Fraction(1, 1 << 20)
M_CRIT_QUADRATIC = (4 * CANONICAL_GL) / CANONICAL_G  # Exact 64/11


def _shrink_tau_exact(y: Fraction, tau: Fraction) -> Fraction:
    if y > tau:
        return y - tau
    if y < -tau:
        return y + tau
    return Fraction(0, 1)


def _divisive_positive_step_exact(
    num: Fraction,
    den_shunt: Fraction,
    g: Fraction = CANONICAL_G,
    g_l: Fraction = CANONICAL_GL,
    tau: Fraction = CANONICAL_TAU,
) -> Fraction:
    y = (g * num) / (g_l + g * (abs(num) + den_shunt))
    return _shrink_tau_exact(y, tau)


def winner_isolation_band_check(
    u_loss: object,
    cprop_winner: object,
    cprop_peer: object,
    separatrix_product: object = Fraction(1, 50),
) -> Dict[str, object]:
    """Verify Law 2 winner-isolation separatrix band: failed winner latches while peers stay 0."""
    ul = admit_nonneg_fraction(u_loss, "u_loss")
    cw = admit_nonneg_fraction(cprop_winner, "cprop_winner")
    cp = admit_nonneg_fraction(cprop_peer, "cprop_peer")
    sep = admit_positive_fraction(separatrix_product, "separatrix_product")
    if cw >= 1 or cp >= 1:
        raise PhysisRefusal("cprop values must lie in [0, 1)")
    win_prod = ul * cw * cw
    peer_prod = ul * cp * cp
    winner_latches = win_prod > sep
    peer_spills = peer_prod > sep
    isolated = winner_latches and (not peer_spills)
    return {
        "isolated": isolated,
        "winner_latches": winner_latches,
        "peer_spills": peer_spills,
        "winner_product_exact": str(win_prod),
        "peer_product_exact": str(peer_prod),
        "separatrix_exact": str(sep),
        "upstream_theia_version": getattr(theia, "__version__", "unknown"),
        "upstream_arche_version": getattr(arche_dynamics, "__version__", "unknown"),
    }


def subcritical_bridge_decay_exact(
    m_self: int,
    z0: object,
    steps: int = 24,
    tau: object = Fraction(1, 64),
) -> Dict[str, object]:
    """Verify Law 3 sub-critical quadratic bridge ``m < m_crit = 64/11`` decays cleanly to 0."""
    if isinstance(m_self, (bool, np.bool_)) or not isinstance(m_self, (int, np.integer)) or int(m_self) < 1:
        raise PhysisRefusal("m_self must be a positive integer")
    if isinstance(steps, (bool, np.bool_)) or not isinstance(steps, (int, np.integer)) or int(steps) < 1:
        raise PhysisRefusal("steps must be a positive integer")
    m_int = int(m_self)
    z = admit_nonneg_fraction(z0, "z0")
    tauf = admit_positive_fraction(tau, "tau")
    if z >= 1:
        raise PhysisRefusal("z0 must lie in [0, 1)")
    subcritical = Fraction(m_int, 1) < M_CRIT_QUADRATIC
    z_cur = z
    zero_tick = None
    scale = 1 << 24
    for t in range(1, int(steps) + 1):
        z2 = z_cur * z_cur
        y = (CANONICAL_G * m_int * z2) / (CANONICAL_GL + CANONICAL_G * m_int * z2)
        nxt = _shrink_tau_exact(y, tauf)
        if nxt == 0:
            z_cur = Fraction(0, 1)
            zero_tick = t
            break
        num_ceil = (nxt.numerator * scale + nxt.denominator - 1) // nxt.denominator
        z_cur = Fraction(num_ceil, scale)
    return {
        "m_self": m_int,
        "m_crit_exact": str(M_CRIT_QUADRATIC),
        "is_subcritical": subcritical,
        "final_upper_bound_exact": str(z_cur),
        "hit_exact_zero": z_cur == 0,
        "zero_tick": zero_tick,
    }


def demorgan_silence_gate_exact(
    u_loss: object,
    delta_v: object,
    tau_gate: object = Fraction(1, 1024),
) -> Dict[str, object]:
    """Positive-cone 2-stage De Morgan silence gate ``loss_quiet2^2 * delta_v`` (Law 3)."""
    ul = admit_nonneg_fraction(u_loss, "u_loss")
    dv = admit_nonneg_fraction(delta_v, "delta_v")
    tg = admit_positive_fraction(tau_gate, "tau_gate")
    if ul > 1 or dv > 1:
        raise PhysisRefusal("u_loss and delta_v must lie in [0, 1]")

    la1 = _divisive_positive_step_exact(8 * ul, Fraction(0, 1), tau=Fraction(0, 1))
    la2 = _divisive_positive_step_exact(8 * la1, Fraction(0, 1), tau=Fraction(0, 1))
    shunt1 = 64 * (la1 + la2 + la2 * la2)
    lq1 = _divisive_positive_step_exact(Fraction(8, 1), shunt1, tau=Fraction(0, 1))
    lq2 = _divisive_positive_step_exact(8 * lq1 * lq1, shunt1, tau=Fraction(0, 1))
    gated_num = lq2 * lq2 * dv
    dv_clean = _shrink_tau_exact(gated_num, tg)
    return {
        "u_loss_exact": str(ul),
        "delta_v_exact": str(dv),
        "loss_amp2_exact": str(la2),
        "loss_quiet2_exact": str(lq2),
        "dv_clean_exact": str(dv_clean),
        "silenced_exact_zero": dv_clean == 0,
        "passed_visual_reset": dv_clean > 0,
    }


def bounded_table_fetch_dw(table: Sequence[int], addr: int) -> int:
    """Bounded little-endian 16-bit word fetch (scrubbed ``DelayedMemoryVCMSBridge.fetchDW``)."""
    if isinstance(addr, (bool, np.bool_)) or not isinstance(addr, (int, np.integer)) or int(addr) < 0:
        raise PhysisRefusal("addr must be a non-negative integer")
    if isinstance(table, (str, bytes, dict, bool, np.bool_)):
        raise PhysisRefusal("table must be a sequence of byte integers in 0..255")
    tlist = list(table)
    a = int(addr)
    if a + 1 >= len(tlist):
        raise PhysisRefusal(f"addr {a}..{a + 1} out of bounds for table length {len(tlist)}")
    lo = tlist[a]
    hi = tlist[a + 1]
    for label, v in (("lo", lo), ("hi", hi)):
        if isinstance(v, (bool, np.bool_)) or not isinstance(v, (int, np.integer)) or not (0 <= int(v) <= 255):
            raise PhysisRefusal(f"table byte {label}={v!r} must be an int in 0..255")
    return int(lo) + 256 * int(hi)


def guarded_table_dispatch(
    k_bound: int,
    table: Sequence[int],
    base: int,
    idx: int,
    jump: Callable[[int, object], object],
    wall: Callable[[object], object],
    state: object,
) -> object:
    """Execute ``Physis.Discrete.DelayedMemoryVCMSBridge.guarded_dispatch`` (VCD_06)."""
    if isinstance(k_bound, (bool, np.bool_)) or not isinstance(k_bound, (int, np.integer)):
        raise PhysisRefusal("k_bound must be an integer")
    if not (0 <= int(k_bound) <= 64):
        raise PhysisRefusal(f"VCD_06 prefix bound requires 0 <= K <= 64, got {k_bound}")
    if isinstance(base, (bool, np.bool_)) or not isinstance(base, (int, np.integer)) or int(base) < 0:
        raise PhysisRefusal("base must be a non-negative integer")
    if isinstance(idx, (bool, np.bool_)) or not isinstance(idx, (int, np.integer)) or int(idx) < 0:
        raise PhysisRefusal("idx must be a non-negative integer")
    if int(idx) < int(k_bound):
        offset = (2 * int(idx)) % 256
        target = bounded_table_fetch_dw(table, int(base) + offset)
        return jump(target, state)
    return wall(state)


@dataclass(frozen=True)
class ModalControllerConfig:
    """S_K-symmetric positive-cone discrete modal controller configuration (Laws 1-6, v2.17)."""

    n_channels: int = 7
    rejection_threshold: Fraction = Fraction(1, 2)
    u_loss_low: Fraction = Fraction(6, 25)
    u_loss_high: Fraction = Fraction(17, 50)
    refractory_ticks: int = 2


class PositiveConeModalController:
    """S_K-symmetric positive-cone controller with De Morgan anti-coffin and AC refractory flush."""

    def __init__(self, config: ModalControllerConfig | None = None) -> None:
        self.cfg = config or ModalControllerConfig()
        if isinstance(self.cfg.n_channels, bool) or self.cfg.n_channels < 2:
            raise PhysisRefusal("n_channels must be an integer >= 2")
        k = self.cfg.n_channels
        self.rej: List[Fraction] = [Fraction(0, 1)] * k
        self.waking_is: List[Fraction] = [Fraction(0, 1)] * k
        self.deep_id: List[Fraction] = [Fraction(0, 1)] * k
        self.refractory_countdown: int = 0
        self.flush_count: int = 0

    def blocked_mask(self) -> List[bool]:
        th = self.cfg.rejection_threshold
        return [
            (self.rej[i] >= th) or (self.waking_is[i] >= th) or (self.deep_id[i] >= th)
            for i in range(self.cfg.n_channels)
        ]

    def is_k_of_k_coffin(self) -> bool:
        return all(self.blocked_mask())

    def apply_step(
        self,
        action_idx: int,
        u_loss: object,
        delta_v: object,
        modal_overlay: bool = False,
        nrem_sleep: bool = False,
    ) -> Dict[str, object]:
        if isinstance(action_idx, (bool, np.bool_)) or not isinstance(action_idx, (int, np.integer)):
            raise PhysisRefusal("action_idx must be an integer")
        ai = int(action_idx)
        if not (0 <= ai < self.cfg.n_channels):
            raise PhysisRefusal(f"action_idx {ai} out of range 0..{self.cfg.n_channels - 1}")
        ul = admit_nonneg_fraction(u_loss, "u_loss")
        dv = admit_nonneg_fraction(delta_v, "delta_v")

        dm = demorgan_silence_gate_exact(ul, dv)
        if dm["passed_visual_reset"]:
            self.rej = [Fraction(0, 1)] * self.cfg.n_channels

        if ul >= self.cfg.u_loss_low:
            if ul <= self.cfg.u_loss_high:
                self.rej[ai] = Fraction(3, 4)
                if modal_overlay:
                    self.waking_is[ai] = Fraction(3, 4)
            else:
                for i in range(self.cfg.n_channels):
                    self.rej[i] = Fraction(3, 4)

        if nrem_sleep:
            for i in range(self.cfg.n_channels):
                self.deep_id[i] = (Fraction(3, 4) * self.deep_id[i]) + (Fraction(1, 4) * self.waking_is[i])

        flushed = False
        if self.refractory_countdown > 0:
            self.refractory_countdown -= 1
        elif self.is_k_of_k_coffin():
            self.rej = [Fraction(0, 1)] * self.cfg.n_channels
            self.waking_is = [Fraction(0, 1)] * self.cfg.n_channels
            self.refractory_countdown = self.cfg.refractory_ticks
            self.flush_count += 1
            flushed = True

        free_channels = [i for i, blk in enumerate(self.blocked_mask()) if not blk]
        return {
            "flushed_coffin": flushed,
            "free_channels": free_channels,
            "blocked_count": self.cfg.n_channels - len(free_channels),
            "deep_id_preserved": [str(v) for v in self.deep_id],
            "demorgan_visual_reset": dm["passed_visual_reset"],
        }

    def select_channel_symmetric(self, proposal_scores: Sequence[object]) -> int:
        scores = admit_vector_exact(proposal_scores, "proposal_scores", expected_len=self.cfg.n_channels)
        blocked = self.blocked_mask()
        candidates = [i for i in range(self.cfg.n_channels) if not blocked[i]]
        if not candidates:
            candidates = list(range(self.cfg.n_channels))
        best = candidates[0]
        for idx in candidates[1:]:
            if scores[idx] > scores[best]:
                best = idx
        return best


class ByrnesResidualAssessor:
    """Positive-cone Byrnes thought-selection & residual-assessor microcircuit."""

    def __init__(self, n_proposals: int, eps: Fraction = Fraction(1, 16)) -> None:
        if isinstance(n_proposals, bool) or n_proposals < 2:
            raise PhysisRefusal("n_proposals must be >= 2")
        self.n_proposals = n_proposals
        self.eps = admit_positive_fraction(eps, "eps")

    def assess(
        self,
        proposals: Sequence[object],
        predicted_values: Sequence[object],
        somatic_deficit: object,
    ) -> List[Fraction]:
        props = admit_vector_exact(proposals, "proposals", expected_len=self.n_proposals)
        preds = admit_vector_exact(predicted_values, "predicted_values", expected_len=self.n_proposals)
        deficit = admit_nonneg_fraction(somatic_deficit, "somatic_deficit")
        out: List[Fraction] = []
        for p, v in zip(props, preds, strict=True):
            num = p * (Fraction(1, 1) + v)
            den = self.eps + deficit + abs(num) + Fraction(1, 2)
            out.append(num / den)
        return out


class BehavioralWatchdog:
    """Full-spectrum 6-class behavioral pathology watchdog (Law 6 / MMS_06)."""

    def __init__(self, window: int = 64) -> None:
        if isinstance(window, bool) or window < 4:
            raise PhysisRefusal("window must be an integer >= 4")
        self.window = window
        self._records: List[Dict[str, object]] = []

    def observe(
        self,
        *,
        in_overlay: bool,
        is_idle: bool,
        is_noop: bool,
        in_loop: bool,
        action_id: int,
        made_progress: bool,
    ) -> Dict[str, object]:
        if isinstance(action_id, (bool, np.bool_)) or not isinstance(action_id, (int, np.integer)) or int(action_id) < 0:
            raise PhysisRefusal(f"action_id must be a non-negative non-bool integer, got {action_id!r}")
        self._records.append(
            {
                "overlay": bool(in_overlay),
                "idle": bool(is_idle),
                "noop": bool(is_noop),
                "loop": bool(in_loop),
                "action_id": int(action_id),
                "progress": bool(made_progress),
            }
        )
        if len(self._records) > self.window:
            self._records.pop(0)
        n = len(self._records)
        overlay_duty = Fraction(sum(1 for r in self._records if r["overlay"]), n)
        idle_duty = Fraction(sum(1 for r in self._records if r["idle"]), n)
        noop_duty = Fraction(sum(1 for r in self._records if r["noop"]), n)
        loop_duty = Fraction(sum(1 for r in self._records if r["loop"]), n)
        prog_duty = Fraction(sum(1 for r in self._records if r["progress"]), n)
        counts: Dict[int, int] = {}
        for r in self._records:
            a = int(r["action_id"])
            counts[a] = counts.get(a, 0) + 1
        dom_share = Fraction(max(counts.values()), n)
        flags: List[str] = []
        if overlay_duty >= Fraction(2, 5):
            flags.append("MENU_OVERLAY_TRAP")
        if idle_duty >= Fraction(1, 2):
            flags.append("AWAKE_CATATONIA")
        if noop_duty >= Fraction(11, 20):
            flags.append("NOOP_GRIND")
        if loop_duty >= Fraction(1, 4):
            flags.append("SPATIAL_LOOP_TRAP")
        if dom_share >= Fraction(17, 20) and prog_duty == 0:
            flags.append("HABIT_LOCK")
        if n >= self.window and prog_duty <= Fraction(1, 25):
            flags.append("ZERO_FORWARD_PROGRESS_VELOCITY")
        return {
            "window_len": n,
            "flags": flags,
            "healthy": len(flags) == 0,
            "overlay_duty_exact": str(overlay_duty),
            "idle_duty_exact": str(idle_duty),
            "noop_duty_exact": str(noop_duty),
            "progress_duty_exact": str(prog_duty),
        }
