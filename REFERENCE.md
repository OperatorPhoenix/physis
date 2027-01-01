# physis (`physis-dynamics`): Technical Reference

Agent-ready technical specification for `physis` (`physis-dynamics`), covering package coordinates, CLI flags, Python API signatures, certificate schemas, formal contract boundaries (`D1–D6`, `PL1–PL7`, `DLB_01–DLB_03`, `VCD_06`, `PHYSIS-C01A..C16`), compiled Lean 4 theorem anchors, and extended verification scripts.

---

## 1. Package and Build Coordinates

| Field | Value |
| :--- | :--- |
| GitHub Repository | `https://github.com/OperatorPhoenix/physis` |
| PyPI Distribution Name | `physis-dynamics` (collision-safe; short name `physis` collides on PyPI) |
| Python Import Path | `import physis_dynamics as physis` |
| Package Version | `0.1.4` |
| Python Runtime | `>=3.10` (`3.10–3.12+` tested; zero `torch`, zero bare `assert` statements) |
| Python Dependencies | `numpy>=1.24`, `arche-dynamics>=0.1.6,<0.2`, `theia-dynamics>=0.1.6,<0.2` |
| Lean 4 Root and Toolchain | `Physis` (`Physis.lean`, `leanprover/lean4:v4.32.1`, `36` compiled modules: `28` `Physis.Developmental.*`, `7` `Physis.Discrete.*`, `1` `Physis.Bridge.ContinuousDiscreteCorrespondence`) |
| Lean 4 Proof Audit | `1,037` compiled declarations (`746` primary / `497` primary theorems [`486 law` + `11 point`] / `291` compiler auxiliaries); `0 sorry`; standard axioms `[Classical.choice, Quot.sound, propext]` only |
| Upstream Lean Pins | `arche-dynamics` (`f720290e39d7e282e2d97f2bce05de5dc96db210`), `theia` (`93c83fe25a1783a3706cd325d8875fc76d725d34`) |
| Substrate Independence | `Physis.Developmental.*` is an independent differential-equation substrate on $\mathbb{R}$; `Physis.Discrete.*` and `Physis.Bridge.*` build on `arche-dynamics` and `theia-dynamics`. |
| License | `MITNC-1.1` (`LicenseRef-MITNC-1.1`, `LICENSE`) |

### Clean-Environment CLI Commands

```bash
pip install "arche-dynamics>=0.1.6" "theia-dynamics>=0.1.6" "physis-dynamics>=0.1.4"

# Run all 21 exact rational Semantic C14 v3 certificates (JSON report on stdout, exit 0 iff all certified)
# Python 3.10: use -I -B -O -X utf8 (Python 3.11+: add -P for safe-path isolation)
python -I -B -O -X utf8 -m physis_dynamics self-check
physis-dynamics self-check

# Verify all 36 Lean 4 modules with zero warnings
lake build Physis --wfail
```

---

## 2. Public Python API and Certificate Architecture (`src/physis_dynamics/`)

| Module | Public Symbols |
| :--- | :--- |
| `developmental.py` | `MindSpec`, `AdapterSpec`, `weber_norm_exact`, `leaky_field_step_exact`, `hebbian_decay_step_exact`, `sleep_distill_step_exact`, `homeostatic_stock_step_exact`, `d4_isotropic_stencil_step_exact`, `perm_vec_exact`, `euler_cauchy_contraction_check`, `verify_d1_d6_contract` |
| `discrete_modal.py` | `ModalControllerConfig`, `PositiveConeModalController`, `ByrnesResidualAssessor`, `BehavioralWatchdog`, `bounded_table_fetch_dw`, `guarded_table_dispatch`, `winner_isolation_band_check`, `subcritical_bridge_decay_exact`, `demorgan_silence_gate_exact` |
| `bridge.py` | `pos_cone_weber_step_exact`, `dual_rail_weber_diff_exact`, `monomial_response_exact`, `mutual_shunt_target_exact`, `certify_c1_positive_cone_leaky_weber_conjugacy` (`PHYSIS-C09`), `certify_c1_dual_rail_cocontraction` (`PHYSIS-C10`), `certify_c1_contractive_deadzone_uniform_bound` (`PHYSIS-C11`), `certify_c1_lipschitz_gronwall_deadzone_bound` (`PHYSIS-C12`), `certify_c1_obstruction_deadzone_vs_euler` (`PHYSIS-C13`), `certify_c1_obstruction_saddle_node_gap` (`PHYSIS-C14`), `certify_c1_obstruction_integer_quantization_gap` (`PHYSIS-C15`), `certify_c1_obstruction_zerosum_cfl_async` (`PHYSIS-C16`), `run_bridge_certificates` |
| `certificates.py` | `PhysisRefusal`, `certify_d2_leaky_field_box` (`PHYSIS-C01A`), `certify_d3_euler_cauchy_contraction` (`PHYSIS-C01B`), `certify_d4_sk_leaky_field_equivariance` (`PHYSIS-C01C`), `certify_d1_d6_invariant_box`, `certify_sk_channel_symmetry` (`PHYSIS-C02`), `certify_weber_pointwise_confinement`, `certify_weber_finite_sweep_confinement` (`PHYSIS-C04B`), `certify_weber_asymptotic_simultaneous_scaling`, `audit_pl1_pl7_contract_obligations`, `certify_weber_norm_and_sleep_distillation` (`PHYSIS-C04`), `certify_anti_coffin_loop_breaker` (`PHYSIS-C05`), `certify_demorgan_silence_gate` (`PHYSIS-C06`), `certify_vcd06_bounded_table_dispatch` (`PHYSIS-C07`), `certify_byrnes_residual_assessor` (`PHYSIS-C08`), `run_all_certificates` (`21` total SHA-256-sealed Semantic `C14` v3 certificates), `verify_physis_receipt_integrity` |
| `epistemic.py` | `EPISTEMIC_FIREWALL_TIERS`, `classify_claim_tier`, `epistemic_firewall_summary` |

### Certificate Semantics (Semantic `C14` v3)

Every certificate checks each Lean hypothesis from the caller's exact `Fraction` inputs (zero hardcoded `True` premises). Each bridge receipt (`PHYSIS-C09`–`PHYSIS-C16`) carries `scope_regime` and a non-empty `excluded_generalizations` list. Receipts are sealed with a SHA-256 digest checked by `verify_physis_receipt_integrity(receipt)`. Whenever a premise fails (such as `scales = [1]` or `x = 0` in asymptotic scaling), the function returns a sealed refuted receipt (`holds = False`, `applicability_status = "refuted"`, `certificate_status = "bounded_incomplete"`).

---

## 3. Formal Mathematical Contracts and Boundaries

### 3.1 Continuous Developmental Contracts (`D1–D6`, Three-Proposition Weber, and `PL1–PL7`)

1. **`D1` Closed 7-Species Grammar.** Leaky integrative fields, two-timescale Hebbian/sleep-distillation synapses, non-negative homeostatic stocks, thermodynamic valence potentials, bounded phase oscillators in $[0, 1)$, simplex competition kernels, and bounded capacity/motive readouts (`max_gain <= 16`, positive-floor denominators $\varepsilon > 0$; hard step indicators excluded).
2. **`D2` Invariant Box (`PHYSIS-C01A`).** $x' = (1 - \Delta t\,\lambda)\,x + \Delta t\,d \in [-B, B]$ whenever $|x| \le B$, $|d| \le \lambda B$, and $0 \le \Delta t \cdot \lambda \le 1$. Crossing $\Delta t \cdot \lambda > 2$ triggers oscillatory explicit-Euler blowup.
3. **`D3` Single-Step Half-Grain vs. Multi-Grain Diagnostic (`PHYSIS-C01B`).** The unconditional single-step half-grain bound $\frac{\Delta t^2 |\lambda|}{4}|\lambda x - d|$ holds for every valid $\Delta t > 0, \lambda > 0, \Delta t \cdot \lambda \le 1$. Multi-grain horizon-1 ratios (`G = 16, 32, 64`) contract ($\le 3/5$) only in the small-$\Delta t \cdot \lambda$ regime and fail at the deadbeat wall $\Delta t \cdot \lambda = 1$ ($\approx 42.34$); the theorem verdict `holds` tracks the unconditional Lean single-step bound while reporting the fixed-$G$ ratio separately.
4. **`D4` Exact `Fraction(0)` Equivariance (`PHYSIS-C01C`, `PHYSIS-C02`, `PHYSIS-C08`).** Exact rational `0/1` residual under $S_M \times S_A \times S_B \times S_k \times D_4$ for `leakyFieldStep`, `weberNorm`, and `byrnesResidualAssessor`.
5. **Three Separate Weber Propositions.** For $w(x; \varepsilon, \bar{s}) = x / (|x| + \bar{s} + \varepsilon)$ with $\varepsilon > 0, \bar{s} \ge 0$: (a) pointwise confinement gives $|w(x; \varepsilon, \bar{s})| < 1$ for all $x \in \mathbb{Q}$; (b) finite-sweep confinement requires `len(scales) >= 2` and $\max(\mathrm{scales})/\min(\mathrm{scales}) \ge 400$ by default (narrower or single-point sweeps return a refuted receipt); (c) asymptotic simultaneous signal+background scaling requires $x \ne 0$ and strictly increasing positive `scales`, scaling $(c x, c \bar{s})$ together so $|w(c x; \varepsilon, c \bar{s}) - x / (\bar{s} + |x|)| \le \varepsilon / (c (\bar{s} + |x|))$. Fixed-background scaling ($c = 100$ at $x = \bar{s} = 1/2, \varepsilon = 1/16$) gives $800/809 \approx 0.9889$, while simultaneous scaling gives $800/1601 \approx 0.4997$ (true limit $1/2$).
6. **`PL1–PL7` Separation (Lean vs. Python Runtime).** The Lean 4 suite `Physis/Developmental/PhysicalLawContract.lean` (`§1–§7`) proves template uniformity (`§1`), thermodynamic valence no-arbitrage (`§2`), spectral Gram-energy conservation and sleep twins (`§3`), quotient-exact scaling and ontogenetic authority (`§4`), humoral firewall and egocentric frame invariance (`§5`), closed re-afference and ideomotor pullback (`§6`), and scale homogeneity with adaptive Weber and $\sqrt{d}$ arbor scaling (`§7`). Separately, the Python runtime helper `audit_pl1_pl7_contract_obligations` runs `7` `MindSpec`/`AdapterSpec` checks: `3` exact-rational checks (CFL/positive-floor pins, nontrivial finite-sweep Weber confinement, exact `0/1` $S_K$ equivariance) plus `4` structural `MindSpec` attribute checks (closed grammar, no step counter, causal reachability, world-blind core).

### 3.2 Discrete Positive-Cone Control (`Physis.Discrete.*`)

- Sub-critical working bridge: $m_{\mathrm{crit}} = 4 g_L / g = 64/11 \approx 5.818$ is the smooth $\tau = 0$ threshold (asymptotic decay without non-zero latch). Exact finite-step extinction to `0.0` requires $\tau > 0$ (at $\tau = 2^{-20}$, $m = 5$ reaches `0.0` in `17` ticks while $m = 6$ stays latched near `0.587`; at $\tau = 1/64$, $m = 6$ extinguishes at tick `33`).
- `DLB_01` De Morgan numerator silence gate (`PHYSIS-C06`): exact `Fraction(0)` relief on punished visual-flux transitions holds conditional on `hquench` (e.g., inside the winner-isolation band $u_{\mathrm{loss}} \in [0.24, 0.34]$). Weak inputs such as $u_{\mathrm{loss}} = 1/1000$ fail `hquench` and do not zero the gate.
- `DLB_02` $(K-1)$-of-$K$ anti-coffin (`PHYSIS-C05`): preserves $K - 1$ latches with zero peer erosion and fires an AC-coupled flush only on a $K$-of-$K$ union block. The flush clears transient `rej` latches and waking scratchpad `is` while sparing NREM-consolidated slow memory `id`. In `select_channel_symmetric`, exact score ties break deterministically by lowest index ($S_K$-equivariant on distinct scores).
- `VCD_06` bounded pointer-table dispatch (`PHYSIS-C07`) and `DLB_03` rolling-window overlay watchdog: clean-room scrubbed (`0` proprietary hardware/emulator tokens).

### 3.3 Continuous–Discrete Bridge and Five Conditional Obstructions (`Physis.Bridge.ContinuousDiscreteCorrespondence`)

| Certificate | Compiled Lean 4 Theorem (`Physis.Bridge.ContinuousDiscreteCorrespondence.*`) | Exact Scope and Excluded Generalizations |
| :--- | :--- | :--- |
| `PHYSIS-C09` | `C1_exact_positive_cone_leaky_weber_conjugacy` (companion: `C1_single_rail_negative_input_obstruction`) | One-step equality `posConeWeberStep = leakyFieldStep` on $x \ge 0$ at $\tau = 0, r = \Delta t \cdot \lambda \le 1$, `motiveForce` at $\bar{s} = 0$, synchronous $S_K$ equivariance, octave Euler stability. Excludes $x < 0$ (where single-rail clamping vanishes while signed `weberNorm < 0`), $\tau > 0$, and coupled multi-organ forcing. |
| `PHYSIS-C10` | `C1_dual_rail_signed_weber_cocontraction_identity` | Cross-shunted dual rails $(x^+, x^-) \in [0, \infty)^2$: $F^+ - F^- = (x^+ - x^-)/(\varepsilon + \bar{s} + \lvert x^+ - x^- \rvert + 2 \min(x^+, x^-))$. Equals signed `weberNorm` iff $x^+ = x^- \lor \min(x^+, x^-) = 0$; damped otherwise. Excludes coupled multi-organ temporal dynamics. |
| `PHYSIS-C11` | `C1_contractive_deadzone_all_time_uniform_error_bound` | Scalar $L$-Lipschitz ($0 \le L < 1$), $r \in (0, 1], \tau \ge 0$: all-time uniform bound $(1 - r(1-L))^t \lvert x_0 - z_0 \rvert + \tau / (1 - L)$ for all $t \in \mathbb{N}$ (exact iterated scalar equality at $\tau = 0, x_0 = z_0$). Excludes $L \ge 1$ and vector systems without contraction norm. |
| `PHYSIS-C12` | `C1_lipschitz_finite_horizon_gronwall_deadzone_bound` | Scalar $L > 1$: exponentially growing finite-horizon discrete Grönwall bound $(1 + r(L-1))^t \lvert x_0 - z_0 \rvert + \tau ((1 + r(L-1))^t - 1) / (L - 1)$ plus single-step $O(\Delta t^2)$ Euler half-grain bound. Excludes uniform $t \to \infty$ bounds. |
| `PHYSIS-C13` | `C1_obstruction_deadzone_noninvertible_vs_euler_positivity` | Conditional Obstruction 1 (fixed coordinate, $r = 1$): zero-drive Euler ($0 < \Delta t \cdot \lambda < 1$) stays positive and injective for all $n$; $r = 1$ `shrinkTau` collapses $(0, \tau]$ to `0` in 1 tick. Excludes fractional $0 < r < 1$ (retains geometric tails per `CTS_06`) and arbitrary nonlinear homeomorphisms. |
| `PHYSIS-C14` | `C1_obstruction_saddle_node_gap_infinite_horizon_divergence` | Conditional Obstruction 2 (unadjusted quadratic latch): in load gap $c \in (c^*(m_s, \tau), m_s/4)$ from $z_0 = 1/2$, $\tau = 0$ stays $\ge 1/2$ forever while $\tau > 0, r = 1$ collapses to `0` in finite time (witness: $m_s = 16, \tau = 1/5, c = 7/2$, collapse tick `3`). Excludes parameter-remapped loads and arbitrary coordinate maps. |
| `PHYSIS-C15` | `C1_obstruction_native_integer_multiplicity_quantization_gap` | Conditional Obstruction 3 (single-edge fixed $g, g_L, z$): midpoint continuous weight $w = 1/2$ keeps uniform gap $\ge g z g_L / (2 (g_L + g M_{\max} z)^2)$ from single-edge $m \in \{0, \dots, M_{\max}\}$. Excludes rescaled $g / g_L$ or multi-node rational circuits. |
| `PHYSIS-C16` | `C1_obstruction_single_rail_zerosum_and_async_gauss_seidel_asymmetry` | Conditional Obstructions 4–5 (fixed single-rail and scheduling): (a) nonnegative zero-sum forces $z = 0$; (b) stiff Euler CFL $1 < \Delta t \cdot \lambda < 2$ flips polarity while convex $r \in (0, 1]$ stays $\ge 0$; (c) sequential Gauss–Seidel on symmetric 2-node shunt ($0 < g \le g_L, z_0 > 0$) breaks $S_2$ symmetry in 1 sweep ($f(z_0, z_0) < f(z_0, f(z_0, z_0))$). Excludes dual-rail encodings and synchronous updates. |

Open Research Question: Whether a general nonlinear topological conjugacy or homeomorphism exists between the full coupled continuous (`Physis.Developmental.*`) and discrete (`Physis.Discrete.*`) architectures under arbitrary coordinate transformations remains an open research question.

---

## 4. Compiled Lean 4 Theorem Anchors, Epistemic Firewall, and Provenance

Selected primary declarations verified in `public_theorem_index.json` (`0 sorry`, `[Classical.choice, Quot.sound, propext]`):

- Continuous (`Physis.Developmental.*`): `leakyFieldStep_mem_Icc`, `leakyFieldStep_unstable_of_dt_lam_gt_two`, `leakyFieldStep_half_grain_bound`, `permVec_leakyFieldStep_equivariant`, `permVec_weberNorm_equivariant`, `permVec_byrnesResidualAssessor_equivariant`, `weberNorm_abs_lt_one`, `weberNorm_asymptotic_scale_free`, `sleepDistillStep_mem_Icc`, `mandatorySleepTwin_awakeFrozen_and_totalBox`, `quiescentFixedPoint_iter`, `conjugatedWorld_coupled_iter_bisimulation`, `blindNewborn_orbit_chance_ceiling`, `logisticPatchStep_rest_stationary`, `oneWayGlass_run`.
- Discrete (`Physis.Discrete.*`): `DemonLoopBreakersAndOverlayFlagger.{DLB_01_de_morgan_numerator_silence_gate_eliminates_punished_transition_relief_leak,DLB_02_de_morgan_conjunctive_anticoffin_preserves_k_minus_1_latches_without_peer_erosion,DLB_03_rolling_window_overlay_duty_catches_pingpong_oscillator_missed_by_instantaneous_streak}`, `VCMSBoundedTableLaws.VCD_02_nrem_sleep_distillation_consolidates_waking_latch_with_zero_awake_slow_drift`, `DelayedMemoryVCMSBridge.guarded_dispatch`.
- Bridge (`Physis.Bridge.ContinuousDiscreteCorrespondence.*`): all 10 primary `law`-extent declarations (`C1_exact_positive_cone_leaky_weber_conjugacy`, `C1_single_rail_negative_input_obstruction`, `C1_dual_rail_signed_weber_cocontraction_identity`, `abs_shrinkTau_sub_le`, `C1_contractive_deadzone_all_time_uniform_error_bound`, `C1_lipschitz_finite_horizon_gronwall_deadzone_bound`, and the 4 conditional obstruction theorems above).
- Companion manuscript: `P09` (*Closed-Grammar Developmental Physics, Blind Physical Worlds, and Non-Invasive Observatories for Embodied Systems*).

### Five-Tier Epistemic Firewall (`physis.classify_claim_tier`)

1. Tier 1 (Proved Physical and Mathematical Mechanisms): machine-checked Lean 4 primary theorems (`0 sorry`, standard axioms) paired with exact `Fraction` certificates.
2. Tier 2 (Demonstrated Adaptive Behaviors): reproducible standalone closed-loop runs in `physis-worlds` and `physis-lab`.
3. Tier 3 (Developmental Hypotheses): testable scaling conjectures evaluated empirically without formal completeness proofs.
4. Tier 4 (Operational Interpretations): functional engineering vocabulary anchored to named equations.
5. Tier 5 (Philosophical Conclusions, Out of Formal Scope): zero formal claims regarding phenomenal consciousness, subjective experience, sentience, or moral patienthood.

Authorship and Verification Provenance: Phoenix directed the scientific questions, dynamical contracts, and adversarial falsification standards. Formal Lean 4 proofs and executable verification software were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms only) and clean-environment test suites. Primary source declarations remain separated from Lean compiler auxiliaries.




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), physis, https://github.com/OperatorPhoenix/physis`. Primary external literature engaged across this package and companion manuscript P09 includes Carandini and Heeger (2012, DOI `10.1038/nrn3136`), Kemeny and Snell (1960/1976, ISBN `978-0-387-90192-3`), Golubitsky and Stewart (2005, DOI `10.1142/9789812702067_0002`), Pearl (2009, DOI `10.1017/CBO9780511803161`), Hoel, Albantakis, and Tononi (2013), Hoel (2025, `arXiv:2503.13395`), Feinberg (2019, DOI `10.1007/978-3-030-03858-8`), and Byrnes (2022/2026, *Intro to Brain-Like-AGI Safety*, DOI `10.31219/osf.io/fe36n_v4`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes

```python
from fractions import Fraction
import physis_dynamics as physis

# Run the entire 21-certificate Semantic C14 v3 suite and check every SHA-256 receipt
report = physis.run_all_certificates()
if not report["all_certified"]:
    raise RuntimeError("PHYSIS full certificate suite failed")
for r in report["receipts"]:
    if not physis.verify_physis_receipt_integrity(r):
        raise RuntimeError(f"Receipt integrity failure: {r['certificate_id']}")

# Confirm vacuity refusal on a degenerate single-scale Weber sweep (ratio 1 < 400)
adapter = physis.AdapterSpec(n_sensors=4, eps=Fraction(1, 16), bar_s=Fraction(1, 2))
refuted = physis.certify_weber_finite_sweep_confinement(adapter, scales=[Fraction(1, 1)])
if refuted["holds"] is not False:
    raise RuntimeError("Single-scale Weber vacuity must be refuted")

# Confirm DLB_01 quenching vs. weak-input counterexample
strong = physis.demorgan_silence_gate_exact(Fraction(7, 25), Fraction(4, 5))
weak = physis.demorgan_silence_gate_exact(Fraction(1, 1000), Fraction(4, 5))
if not (strong["silenced_exact_zero"] and not weak["silenced_exact_zero"]):
    raise RuntimeError("DLB_01 conditional quenching separation failed")
print(f"All {report['certificate_count']} certificates verified; vacuity & DLB_01 checks passed.")
```
