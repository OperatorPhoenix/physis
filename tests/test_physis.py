"""Unit, Semantic C14 v3 applicability & 16-class B4 adversarial tests for ``physis-dynamics`` (zero bare asserts)."""

from __future__ import annotations

import copy
import hashlib
import json
import unittest
from fractions import Fraction

import numpy as np

import physis_dynamics as physis
from physis_dynamics import (
    AdapterSpec,
    BehavioralWatchdog,
    MindSpec,
    PhysisRefusal,
    audit_pl1_pl7_contract_obligations,
    bounded_table_fetch_dw,
    certify_anti_coffin_loop_breaker,
    certify_byrnes_residual_assessor,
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
    d4_isotropic_stencil_step_exact,
    epistemic_firewall_summary,
    guarded_table_dispatch,
    run_all_certificates,
    subcritical_bridge_decay_exact,
    verify_physis_receipt_integrity,
    weber_norm_exact,
    winner_isolation_band_check,
)


class TestPhysisDynamicsCore(unittest.TestCase):
    def test_all_certificates_pass_and_verify_integrity(self) -> None:
        report = run_all_certificates()
        self.assertEqual(physis.__version__, "0.1.4")
        self.assertTrue(report["all_certified"])
        self.assertEqual(report["certificate_count"], 21)
        self.assertTrue(report["pl1_pl7_audit"]["all_obligations_passed"])
        self.assertTrue(report["pl1_pl7_audit"]["pl1_pl7_not_certified_from_weber_alone"])
        for r in report["receipts"]:
            self.assertTrue(verify_physis_receipt_integrity(r))
            self.assertEqual(r["schema_version"], "open-library-semantic-c14/v3")
            self.assertTrue(r["theorem_fqn"].startswith("Physis."))

    def test_finding2_weber_three_propositions_and_pl1_pl7_audit(self) -> None:
        adapter = AdapterSpec(eps=Fraction(1, 16), bar_s=Fraction(1, 4), n_sensors=4, n_actuators=4)
        mind = MindSpec(
            d_lat=4, d_act=4, dt=Fraction(1, 16), lam=Fraction(1, 2),
            box_bound=Fraction(1, 1), kb=Fraction(1, 4), lam_sleep=Fraction(1, 4),
        )

        # Proposition 1: pointwise confinement
        pw_ok = certify_weber_pointwise_confinement(Fraction(7, 2), Fraction(1, 16), Fraction(1, 4))
        self.assertTrue(pw_ok["holds"])
        self.assertEqual(pw_ok["theorem_fqn"], "Physis.Developmental.weberNorm_abs_lt_one")
        pw_bad = certify_weber_pointwise_confinement(Fraction(7, 2), Fraction(0, 1), Fraction(1, 4))
        self.assertFalse(pw_bad["holds"])
        self.assertEqual(pw_bad["theorem_applicability"]["applicability_status"], "refuted")

        # Proposition 2: finite sweep refutes scales=[1] and scales=[1, 10] for 400x, certifies [1/20, 1, 20]
        sw_one = certify_weber_finite_sweep_confinement(adapter, [Fraction(1, 1)])
        self.assertFalse(sw_one["holds"])
        self.assertEqual(sw_one["summary"]["sample_count"], 1)
        self.assertEqual(sw_one["summary"]["scale_ratio_exact"], "1")
        self.assertFalse(sw_one["theorem_applicability"]["premises"]["h_min_two_samples"])
        self.assertFalse(sw_one["theorem_applicability"]["premises"]["h_required_scale_ratio"])
        self.assertEqual(sw_one["theorem_applicability"]["applicability_status"], "refuted")
        self.assertTrue(verify_physis_receipt_integrity(sw_one))

        sw_ten = certify_weber_finite_sweep_confinement(adapter, [Fraction(1, 1), Fraction(10, 1)])
        self.assertFalse(sw_ten["holds"])
        self.assertEqual(sw_ten["summary"]["scale_ratio_exact"], "10")
        self.assertFalse(sw_ten["theorem_applicability"]["premises"]["h_required_scale_ratio"])
        self.assertTrue(verify_physis_receipt_integrity(sw_ten))

        sw_400 = certify_weber_finite_sweep_confinement(adapter, [Fraction(1, 20), Fraction(1, 1), Fraction(20, 1)])
        self.assertTrue(sw_400["holds"])
        self.assertEqual(sw_400["summary"]["scale_ratio_exact"], "400")
        self.assertTrue(verify_physis_receipt_integrity(sw_400))

        # Proposition 3: simultaneous signal+background asymptotic scaling
        asym_ok = certify_weber_asymptotic_simultaneous_scaling(
            Fraction(3, 2), Fraction(1, 16), Fraction(1, 4), [Fraction(1, 2), Fraction(2, 1), Fraction(10, 1)]
        )
        self.assertTrue(asym_ok["holds"])
        self.assertEqual(asym_ok["theorem_fqn"], "Physis.Developmental.weberNorm_asymptotic_scale_free")
        self.assertEqual(asym_ok["summary"]["scaling_mode"], "simultaneous_signal_and_background")
        self.assertTrue(verify_physis_receipt_integrity(asym_ok))

        asym_zero_x = certify_weber_asymptotic_simultaneous_scaling(
            Fraction(0, 1), Fraction(1, 16), Fraction(1, 4), [Fraction(1, 1), Fraction(10, 1)]
        )
        self.assertFalse(asym_zero_x["holds"])
        self.assertFalse(asym_zero_x["theorem_applicability"]["premises"]["h_x_nonzero"])
        self.assertTrue(verify_physis_receipt_integrity(asym_zero_x))

        # Explicit 7-obligation PL1-PL7 audit
        audit_fail = audit_pl1_pl7_contract_obligations(mind, adapter, [Fraction(1, 1)])
        self.assertFalse(audit_fail["all_obligations_passed"])
        self.assertIn("PL3", audit_fail["failed_obligations"])
        self.assertEqual(sorted(audit_fail["obligations"].keys()), ["PL1", "PL2", "PL3", "PL4", "PL5", "PL6", "PL7"])

    def test_d2_d3_d4_sleep_and_equivariance_premise_refusals(self) -> None:
        # D2 unstable pin refuted
        d2_bad = certify_d2_leaky_field_box(Fraction(2, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 2), Fraction(0, 1))
        self.assertFalse(d2_bad["holds"])
        self.assertFalse(d2_bad["theorem_applicability"]["premises"]["hdt1"])
        self.assertTrue(verify_physis_receipt_integrity(d2_bad))

        # D3 single-step half-grain bound holds at stiff CFL boundaries (lam=16, dt=1/16 and lam=17, dt=1/32)
        d3_deadbeat = physis.certify_d3_euler_cauchy_contraction(
            Fraction(1, 16), Fraction(16, 1), Fraction(1, 1), Fraction(0, 1)
        )
        self.assertTrue(d3_deadbeat["holds"])
        self.assertTrue(verify_physis_receipt_integrity(d3_deadbeat))
        d3_stiff = physis.certify_d3_euler_cauchy_contraction(
            Fraction(1, 32), Fraction(17, 1), Fraction(1, 1), Fraction(0, 1)
        )
        self.assertTrue(d3_stiff["holds"])
        self.assertTrue(verify_physis_receipt_integrity(d3_stiff))

        # Sleep distillation invalid dt*lam_s > 1 refuted dynamically (zero hardcoded True!)
        slp_bad = certify_weber_norm_and_sleep_distillation(
            Fraction(1, 2), Fraction(-1, 2), Fraction(3, 1), Fraction(1, 2), Fraction(1, 1)
        )
        self.assertFalse(slp_bad["holds"])
        self.assertFalse(slp_bad["theorem_applicability"]["premises"]["hstab"])
        self.assertFalse(slp_bad["theorem_applicability"]["premises"]["h_alpha_in_unit_interval"])
        self.assertTrue(verify_physis_receipt_integrity(slp_bad))

        # Exact operator-to-theorem FQNs
        sk = certify_sk_channel_symmetry([Fraction(1, 1), Fraction(-2, 1)], [1, 0])
        self.assertEqual(sk["theorem_fqn"], "Physis.Developmental.permVec_weberNorm_equivariant")
        byr = certify_byrnes_residual_assessor([Fraction(1, 2), Fraction(1, 4)], [Fraction(0, 1), Fraction(1, 2)], Fraction(1, 8), [1, 0])
        self.assertEqual(byr["theorem_fqn"], "Physis.Developmental.permVec_byrnesResidualAssessor_equivariant")
        self.assertTrue(byr["holds"])

    def test_tamper_and_fidelity_refusal(self) -> None:
        r = certify_anti_coffin_loop_breaker(7)
        bad_hash = copy.deepcopy(r)
        bad_hash["summary"]["n_channels"] = 99
        with self.assertRaises(PhysisRefusal):
            verify_physis_receipt_integrity(bad_hash)

        bad_app = copy.deepcopy(r)
        bad_app["theorem_applicability"]["applicability_status"] = "refuted"
        unsigned = {k: v for k, v in bad_app.items() if k != "receipt_sha256"}
        bad_app["receipt_sha256"] = hashlib.sha256(
            json.dumps(unsigned, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        with self.assertRaises(PhysisRefusal):
            verify_physis_receipt_integrity(bad_app)

        failed_r = certify_weber_norm_and_sleep_distillation(
            Fraction(2, 1), Fraction(0, 1), Fraction(1, 8), Fraction(1, 2), Fraction(1, 1), Fraction(1, 1)
        )
        self.assertFalse(failed_r["holds"])
        bad_cert = copy.deepcopy(failed_r)
        bad_cert["verdict"]["certificate_status"] = "exact_certified"
        unsigned2 = {k: v for k, v in bad_cert.items() if k != "receipt_sha256"}
        bad_cert["receipt_sha256"] = hashlib.sha256(
            json.dumps(unsigned2, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        with self.assertRaises(PhysisRefusal):
            verify_physis_receipt_integrity(bad_cert)

        wd = BehavioralWatchdog(window=4)
        with self.assertRaises(PhysisRefusal):
            wd.observe(in_overlay=False, is_idle=False, is_noop=False, in_loop=False, action_id=True, made_progress=True)
        with self.assertRaises(PhysisRefusal):
            wd.observe(in_overlay=False, is_idle=False, is_noop=False, in_loop=False, action_id=-1, made_progress=True)

    def test_b4_adversarial_type_and_shape_refusals(self) -> None:
        with self.assertRaises(PhysisRefusal):
            weber_norm_exact(True, Fraction(1, 16), Fraction(1, 4))
        with self.assertRaises(PhysisRefusal):
            weber_norm_exact(float("nan"), Fraction(1, 16), Fraction(1, 4))
        with self.assertRaises(PhysisRefusal):
            weber_norm_exact(float("inf"), Fraction(1, 16), Fraction(1, 4))
        with self.assertRaises(PhysisRefusal):
            weber_norm_exact("12", Fraction(1, 16), Fraction(1, 4))
        with self.assertRaises(PhysisRefusal):
            certify_sk_channel_symmetry([], [])
        with self.assertRaises(PhysisRefusal):
            certify_sk_channel_symmetry(np.array([[1.0, 2.0]]), [0, 1])
        with self.assertRaises(PhysisRefusal):
            certify_sk_channel_symmetry(np.array([True, False]), [1, 0])
        with self.assertRaises(PhysisRefusal):
            certify_sk_channel_symmetry([1, 2], [0, 0])

    def test_d4_isotropic_stencil_and_vcd06_and_epistemic(self) -> None:
        grid = [[Fraction(1, 2), Fraction(1, 4)], [Fraction(0, 1), Fraction(3, 4)]]
        nxt = d4_isotropic_stencil_step_exact(grid, Fraction(1, 8), Fraction(0, 1), Fraction(1, 4))
        self.assertEqual(sum(x for row in grid for x in row), sum(x for row in nxt for x in row))

        table = [10, 1, 20, 2, 30, 3, 40, 4]
        self.assertEqual(bounded_table_fetch_dw(table, 0), 266)
        self.assertEqual(guarded_table_dispatch(2, table, 0, 1, lambda t, s: t + s, lambda s: -1, 5), 537)
        self.assertEqual(guarded_table_dispatch(2, table, 0, 2, lambda t, s: t + s, lambda s: -1, 5), -1)

        good = winner_isolation_band_check(Fraction(7, 25), Fraction(3, 5), Fraction(3, 20))
        self.assertTrue(good["isolated"])
        sub = subcritical_bridge_decay_exact(5, Fraction(3, 4), steps=28)
        self.assertTrue(sub["hit_exact_zero"])
        self.assertEqual(len(epistemic_firewall_summary()), 5)

    def test_c1_continuous_discrete_bridge_and_five_obstructions(self) -> None:
        receipts = physis.run_bridge_certificates()
        self.assertEqual(len(receipts), 8)
        for r in receipts:
            self.assertTrue(r["holds"], f"Expected holds=True on {r['certificate_id']}")
            self.assertTrue(verify_physis_receipt_integrity(r))
            self.assertTrue(r["theorem_fqn"].startswith("Physis.Bridge.ContinuousDiscreteCorrespondence."))
            excl = r["summary"].get("excluded_generalizations")
            self.assertIsInstance(excl, list)
            self.assertGreater(len(excl), 0)
            serialized = json.dumps(r).lower()
            self.assertNotIn("no global bijection", serialized)
            self.assertNotIn("no topological conjugacy", serialized)
            self.assertNotIn("exact weight-sharing isomorphism exists", serialized)

        # Planted FAIL / premise-refusal checks across bridge certificates
        neg_x = physis.certify_c1_positive_cone_leaky_weber_conjugacy(x=Fraction(-3, 5))
        self.assertFalse(neg_x["holds"])
        self.assertEqual(neg_x["theorem_applicability"]["applicability_status"], "refuted")
        self.assertTrue(verify_physis_receipt_integrity(neg_x))

        bad_lip = physis.certify_c1_contractive_deadzone_uniform_bound(lip_l=Fraction(2, 1))
        self.assertFalse(bad_lip["holds"])
        self.assertFalse(bad_lip["theorem_applicability"]["premises"]["hL1"])
        self.assertTrue(verify_physis_receipt_integrity(bad_lip))

        safe_c = physis.certify_c1_obstruction_saddle_node_gap(c_gap=Fraction(1, 1), max_ticks=5)
        self.assertFalse(safe_c["holds"])
        self.assertFalse(safe_c["theorem_applicability"]["premises"]["h_witness_collapses_in_gap"])
        self.assertTrue(verify_physis_receipt_integrity(safe_c))

        bad_m = physis.certify_c1_obstruction_integer_quantization_gap(m_max=0)
        self.assertFalse(bad_m["holds"])
        self.assertFalse(bad_m["theorem_applicability"]["premises"]["hM"])
        self.assertTrue(verify_physis_receipt_integrity(bad_m))

        bad_g = physis.certify_c1_obstruction_zerosum_cfl_async(g=Fraction(1, 1), g_l=Fraction(1, 2))
        self.assertFalse(bad_g["holds"])
        self.assertFalse(bad_g["theorem_applicability"]["premises"]["hg_le"])
        self.assertTrue(verify_physis_receipt_integrity(bad_g))


if __name__ == "__main__":
    unittest.main()
