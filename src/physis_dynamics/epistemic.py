"""Five-tier epistemic firewall separating proved mechanisms from philosophical interpretation."""

from __future__ import annotations

from typing import Dict, List, Tuple

EPISTEMIC_FIREWALL_TIERS: Tuple[Dict[str, object], ...] = (
    {
        "tier": 1,
        "code": "proved_mechanism",
        "title": "Proved Physical & Mathematical Mechanisms",
        "standard": (
            "Machine-checked Lean 4 primary theorems (0 sorry, standard axioms "
            "[Classical.choice, Quot.sound, propext]) paired with exact rational/dyadic "
            "verification certificates."
        ),
        "formally_certifiable": True,
    },
    {
        "tier": 2,
        "code": "demonstrated_adaptive_behavior",
        "title": "Demonstrated Adaptive Behaviors",
        "standard": (
            "Reproducible closed-loop experiments in open, zero-proprietary worlds "
            "showing Experienced > Newborn above the S_K orbit chance ceiling, conserved "
            "resource regulation, or deterministic modal trap escape."
        ),
        "formally_certifiable": False,
    },
    {
        "tier": 3,
        "code": "developmental_hypothesis",
        "title": "Developmental Hypotheses",
        "standard": (
            "Mechanistic scaling hypotheses (e.g., open-ended craft, social norms, or "
            "compositional language emergence) tested empirically without formal completeness."
        ),
        "formally_certifiable": False,
    },
    {
        "tier": 4,
        "code": "operational_interpretation",
        "title": "Operational Interpretations",
        "standard": (
            "Functional engineering descriptions of internal channels (somatic deficit, "
            "neuromodulator broadcast, sleep distillation, working slate) grounded in equations."
        ),
        "formally_certifiable": False,
    },
    {
        "tier": 5,
        "code": "philosophical_conclusion",
        "title": "Philosophical Conclusions (Out of Formal Scope)",
        "standard": (
            "Explicitly excluded from formal certification: PHYSIS makes zero formal claims "
            "regarding phenomenal consciousness, subjective experience, sentience, or moral status."
        ),
        "formally_certifiable": False,
    },
)

_TIER_BY_NUM: Dict[int, Dict[str, object]] = {int(t["tier"]): dict(t) for t in EPISTEMIC_FIREWALL_TIERS}


def classify_claim_tier(tier: int, claim_text: str) -> Dict[str, object]:
    """Attach an explicit 5-tier epistemic firewall record to a scientific statement."""
    if isinstance(tier, bool) or not isinstance(tier, int) or tier not in _TIER_BY_NUM:
        raise ValueError(f"Epistemic tier must be an integer in 1..5, got {tier!r}")
    if not isinstance(claim_text, str) or not claim_text.strip():
        raise ValueError("claim_text must be a non-empty string")
    meta = _TIER_BY_NUM[tier]
    return {
        "tier": tier,
        "code": meta["code"],
        "title": meta["title"],
        "formally_certifiable": meta["formally_certifiable"],
        "claim": claim_text.strip(),
        "philosophical_disclaimer": (
            "No formal claim of consciousness, sentience, or moral status is asserted."
        ),
    }


def epistemic_firewall_summary() -> List[Dict[str, object]]:
    """Return a fresh copy of all five epistemic firewall tiers."""
    return [dict(t) for t in EPISTEMIC_FIREWALL_TIERS]
