"""PHYSIS: Continuous developmental physics (D1-D6, PL1-PL7), discrete embodied modal dynamics, and continuous-discrete bridge laws.

PyPI distribution: ``physis-dynamics`` (v0.1.4). Python package: ``physis_dynamics``
(recommended alias: ``import physis_dynamics as physis``). Built atop ``arche-dynamics``
(>=0.1.6) and ``theia-dynamics`` (>=0.1.6). All formal claims are scoped under a strict
5-tier epistemic firewall.
"""

from __future__ import annotations

from .bridge import (
    certify_c1_contractive_deadzone_uniform_bound,
    certify_c1_dual_rail_cocontraction,
    certify_c1_lipschitz_gronwall_deadzone_bound,
    certify_c1_obstruction_deadzone_vs_euler,
    certify_c1_obstruction_integer_quantization_gap,
    certify_c1_obstruction_saddle_node_gap,
    certify_c1_obstruction_zerosum_cfl_async,
    certify_c1_positive_cone_leaky_weber_conjugacy,
    dual_rail_weber_diff_exact,
    monomial_response_exact,
    mutual_shunt_target_exact,
    pos_cone_weber_step_exact,
    run_bridge_certificates,
)

from .certificates import (
    PhysisRefusal,
    audit_pl1_pl7_contract_obligations,
    certify_anti_coffin_loop_breaker,
    certify_byrnes_residual_assessor,
    certify_d1_d6_invariant_box,
    certify_d2_leaky_field_box,
    certify_d3_euler_cauchy_contraction,
    certify_d4_sk_leaky_field_equivariance,
    certify_demorgan_silence_gate,
    certify_sk_channel_symmetry,
    certify_vcd06_bounded_table_dispatch,
    certify_weber_asymptotic_simultaneous_scaling,
    certify_weber_finite_sweep_confinement,
    certify_weber_norm_and_sleep_distillation,
    certify_weber_pointwise_confinement,
    run_all_certificates,
    verify_physis_receipt_integrity,
)
from .developmental import (
    AdapterSpec,
    MindSpec,
    d4_isotropic_stencil_step_exact,
    euler_cauchy_contraction_check,
    hebbian_decay_step_exact,
    homeostatic_stock_step_exact,
    leaky_field_step_exact,
    perm_vec_exact,
    sleep_distill_step_exact,
    verify_d1_d6_contract,
    weber_norm_exact,
)
from .discrete_modal import (
    BehavioralWatchdog,
    ByrnesResidualAssessor,
    ModalControllerConfig,
    PositiveConeModalController,
    bounded_table_fetch_dw,
    demorgan_silence_gate_exact,
    guarded_table_dispatch,
    subcritical_bridge_decay_exact,
    winner_isolation_band_check,
)
from .epistemic import (
    EPISTEMIC_FIREWALL_TIERS,
    classify_claim_tier,
    epistemic_firewall_summary,
)

__version__ = "0.1.4"

__all__ = [
    "__version__",
    "PhysisRefusal",
    "EPISTEMIC_FIREWALL_TIERS",
    "classify_claim_tier",
    "epistemic_firewall_summary",
    "MindSpec",
    "AdapterSpec",
    "weber_norm_exact",
    "leaky_field_step_exact",
    "hebbian_decay_step_exact",
    "sleep_distill_step_exact",
    "homeostatic_stock_step_exact",
    "d4_isotropic_stencil_step_exact",
    "perm_vec_exact",
    "euler_cauchy_contraction_check",
    "verify_d1_d6_contract",
    "ModalControllerConfig",
    "PositiveConeModalController",
    "ByrnesResidualAssessor",
    "BehavioralWatchdog",
    "bounded_table_fetch_dw",
    "guarded_table_dispatch",
    "winner_isolation_band_check",
    "subcritical_bridge_decay_exact",
    "demorgan_silence_gate_exact",
    "pos_cone_weber_step_exact",
    "dual_rail_weber_diff_exact",
    "monomial_response_exact",
    "mutual_shunt_target_exact",
    "certify_d2_leaky_field_box",
    "certify_d3_euler_cauchy_contraction",
    "certify_d4_sk_leaky_field_equivariance",
    "certify_d1_d6_invariant_box",
    "certify_sk_channel_symmetry",
    "certify_weber_pointwise_confinement",
    "certify_weber_finite_sweep_confinement",
    "certify_weber_asymptotic_simultaneous_scaling",
    "audit_pl1_pl7_contract_obligations",
    "certify_weber_norm_and_sleep_distillation",
    "certify_anti_coffin_loop_breaker",
    "certify_demorgan_silence_gate",
    "certify_vcd06_bounded_table_dispatch",
    "certify_byrnes_residual_assessor",
    "certify_c1_positive_cone_leaky_weber_conjugacy",
    "certify_c1_dual_rail_cocontraction",
    "certify_c1_contractive_deadzone_uniform_bound",
    "certify_c1_lipschitz_gronwall_deadzone_bound",
    "certify_c1_obstruction_deadzone_vs_euler",
    "certify_c1_obstruction_saddle_node_gap",
    "certify_c1_obstruction_integer_quantization_gap",
    "certify_c1_obstruction_zerosum_cfl_async",
    "run_bridge_certificates",
    "run_all_certificates",
    "verify_physis_receipt_integrity",
]
