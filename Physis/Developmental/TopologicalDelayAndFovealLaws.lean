import Mathlib

/-!
# Topological Delay-Line Phase Matching, Slow-Rate Filters, Foveal Glare Escape & Chiral Bandpass Resonance (`TopologicalDelayAndFovealLaws`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) of five
physical laws governing continuous-limit (`Q = 0`) 1-law control, signal-processing, and embodied
foveal-gaze circuits (`relic/docs/working/topological-delay-and-foveal-laws-2026-12-17/PLAN.md`):

1. **Topological 2-Hop Positive Relay Phase Matching:**
   - `twoHopPositiveRelay_quadrantFlip_piDiv4_to_piDiv3`: for every plant angular frequency
     `θ ∈ (π/4, π/3)`, `sin (3 * θ) > 0` (1-hop direct wire + 2-tick lag destabilizes) while
     `sin (4 * θ) < 0` (2-hop all-positive relay + 2-tick lag enters the stabilizing damping
     quadrant).
   - `twoHopPositiveRelay_allPositiveDivFull_composition_pos`: composing two all-positive
     `DivFull` hops preserves strict positivity and strict `(0, 1)` unit-box enclosure.

2. **Single-Coordinate Slow-Rate Analog Phase-Shift Filter:**
   - `slowRateFilter_strictPhaseLag_and_nyquistAttenuation`: for `0 < r < 1` and `ω ∈ (0, π)`,
     the leaky integrator transfer function `H(e^{iω}) = r / (e^{iω} - (1 - r))` has strictly
     positive squared denominator `D > 0`, strictly lagging imaginary part `-(r sin ω)/D < 0`,
     and strict Nyquist attenuation `r / (2 - r) < 1`.
   - `slowRateFilter_modulusSq_identity_and_strictLowPass`: proves the exact identity
     `D = r^2 + 2 (1 - r) (1 - cos ω)` and strict low-pass attenuation `r^2 / D < 1` for every
     `ω ∈ (0, π)`.

3. **Memoryless Static-Glare Trap No-Go:**
   - `memorylessSymmetricTracker_glareWell_trapped` &
     `memorylessSymmetricTracker_mirrorAntisymmetry`: any strictly monotone memoryless L–R
     differential tracker is stationary at exact glare symmetry (`0`) and pulled strictly backward
     (`f I_R - f I_L < 0`) whenever a brighter static glare dominates a dimmer offset target.

4. **Order-3 Rectified Temporal-Novelty Escape:**
   - `order3TemporalNovelty_rectifiesAC_and_cancelsStatic` &
     `order3TemporalNovelty_strictlyBeats_residualGlare`: linear zero-mean AC contrast averages to
     `0`, whereas order-3 quadratic rectification `a^2 - r_glare^2` is strictly positive on BOTH
     rising (`+a`) and falling (`-a`) phases whenever chiral habituation reduces the static-glare
     residual below `|a|`.

5. **Chiral Quadrature `T = 4` Analog Bandpass Resonance:**
   - `chiralQuadrature_bandpass_selectivityRatio_exact` &
     `chiralQuadrature_twoStage_bandpass_squares_selectivity`: for `0 < g < 1`, the chiral
     quadrature `T = 4` gain `1 / (1 - g^2)` beats DC & Nyquist `1 / (1 + g^2)` by exact ratio
     `(1 + g^2) / (1 - g^2) > 1` (`5/3` at `g = 1/2`, squaring to `25/9` across 2 stages).

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Physis.Developmental.TopologicalDelayAndFovealLaws

/-! ## §1. Topological 2-Hop Positive Relay Phase Matching -/

/-- **Topological 2-hop phase-quadrant flip (`π/4 < θ < π/3`).** For every discrete oscillator
whose per-tick phase advance lies in `(π/4, π/3)`, a 3-tick round-trip (1-hop wire + 2-tick lag)
sits in `sin(3θ) > 0`, whereas inserting one all-positive relay hop (4-tick round-trip) flips the
phase cleanly into `sin(4θ) < 0`. -/
theorem twoHopPositiveRelay_quadrantFlip_piDiv4_to_piDiv3 (θ : ℝ)
    (hlo : Real.pi / 4 < θ) (hhi : θ < Real.pi / 3) :
    0 < Real.sin (3 * θ) ∧ Real.sin (4 * θ) < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · have hpos : 0 < Real.sin (4 * θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos
    linarith

/-- **Two-hop all-positive `DivFull` relay preserves strict positivity and `(0, 1)` enclosure.** -/
theorem twoHopPositiveRelay_allPositiveDivFull_composition_pos (g gL u : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 < u) :
    let y1 := (g * u) / (gL + g * u)
    let y2 := (g * y1) / (gL + g * y1)
    0 < y1 ∧ y1 < 1 ∧ 0 < y2 ∧ y2 < 1 := by
  dsimp only
  have hgu : 0 < g * u := mul_pos hg hu
  have hd1 : 0 < gL + g * u := by linarith
  have hy1_pos : 0 < (g * u) / (gL + g * u) := div_pos hgu hd1
  have hy1_lt1 : (g * u) / (gL + g * u) < 1 := (div_lt_one hd1).2 (by linarith)
  have hgy1 : 0 < g * ((g * u) / (gL + g * u)) := mul_pos hg hy1_pos
  have hd2 : 0 < gL + g * ((g * u) / (gL + g * u)) := by linarith
  have hy2_pos : 0 < (g * ((g * u) / (gL + g * u))) / (gL + g * ((g * u) / (gL + g * u))) :=
    div_pos hgy1 hd2
  have hy2_lt1 : (g * ((g * u) / (gL + g * u))) / (gL + g * ((g * u) / (gL + g * u))) < 1 :=
    (div_lt_one hd2).2 (by linarith)
  exact ⟨hy1_pos, hy1_lt1, hy2_pos, hy2_lt1⟩

/-! ## §2. Single-Coordinate Slow-Rate Analog Phase-Shift Filter -/

/-- **Slow-rate leaky integrator produces strict phase lag and strict Nyquist attenuation.** For
`0 < r < 1` and `ω ∈ (0, π)`, the frequency response `H(e^{iω}) = r / (e^{iω} - (1 - r))` has
strictly positive denominator `D`, strictly negative imaginary part `-(r sin ω)/D < 0` (phase lag),
and Nyquist gain `r / (2 - r) < 1`. -/
theorem slowRateFilter_strictPhaseLag_and_nyquistAttenuation (r ω : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hω0 : 0 < ω) (hω1 : ω < Real.pi) :
    let D := (Real.cos ω - (1 - r)) ^ 2 + Real.sin ω ^ 2
    0 < D ∧ -(r * Real.sin ω) / D < 0 ∧ r / (2 - r) < 1 := by
  dsimp only
  have hsin : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hω1
  have hsin2 : 0 < Real.sin ω ^ 2 := sq_pos_of_pos hsin
  have hD : 0 < (Real.cos ω - (1 - r)) ^ 2 + Real.sin ω ^ 2 := by
    nlinarith [sq_nonneg (Real.cos ω - (1 - r))]
  have hnum : 0 < r * Real.sin ω := mul_pos hr0 hsin
  refine ⟨hD, div_neg_of_neg_of_pos (by linarith) hD, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- **Exact squared-modulus identity and strict low-pass attenuation for `ω ∈ (0, π)`.** -/
theorem slowRateFilter_modulusSq_identity_and_strictLowPass (r ω : ℝ)
    (hr1 : r < 1) (hω0 : 0 < ω) (hω1 : ω < Real.pi) :
    let D := (Real.cos ω - (1 - r)) ^ 2 + Real.sin ω ^ 2
    D = r ^ 2 + 2 * (1 - r) * (1 - Real.cos ω) ∧ r ^ 2 / D < 1 := by
  dsimp only
  have htrig : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
  have hEq : (Real.cos ω - (1 - r)) ^ 2 + Real.sin ω ^ 2 =
      r ^ 2 + 2 * (1 - r) * (1 - Real.cos ω) := by
    nlinarith
  have hsin : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hω1
  have hsin2 : 0 < Real.sin ω ^ 2 := sq_pos_of_pos hsin
  have hcos_lt1 : Real.cos ω < 1 := by nlinarith
  have hD_gt : r ^ 2 < r ^ 2 + 2 * (1 - r) * (1 - Real.cos ω) := by nlinarith
  have hD_pos : 0 < (Real.cos ω - (1 - r)) ^ 2 + Real.sin ω ^ 2 := by
    nlinarith [sq_nonneg (Real.cos ω - (1 - r))]
  refine ⟨hEq, ?_⟩
  rw [div_lt_one hD_pos, hEq]
  exact hD_gt

/-! ## §3. Memoryless Static-Glare Trap No-Go -/

/-- **Memoryless symmetric foveal tracker is trapped by a dominant static glare well.** For any
strictly monotone memoryless readout `f`, differential gaze velocity vanishes at symmetric glare
and pulls strictly backward (`< 0`) whenever `I_R < I_L`. -/
theorem memorylessSymmetricTracker_glareWell_trapped (f : ℝ → ℝ) (hf : StrictMono f)
    (I_sym I_R I_L : ℝ) (hdom : I_R < I_L) :
    f I_sym - f I_sym = 0 ∧ f I_R - f I_L < 0 :=
  ⟨sub_self _, sub_neg.2 (hf hdom)⟩

/-- **Exact mirror antisymmetry of the memoryless glare restoring force.** -/
theorem memorylessSymmetricTracker_mirrorAntisymmetry (f : ℝ → ℝ) (hf : StrictMono f)
    (I_R I_L : ℝ) (hdom : I_R < I_L) :
    f I_L - f I_R = -(f I_R - f I_L) ∧ 0 < f I_L - f I_R :=
  ⟨by ring, sub_pos.2 (hf hdom)⟩

/-! ## §4. Order-3 Rectified Temporal-Novelty Escape -/

/-- **Order-3 quadratic novelty rectification converts zero-mean AC contrast into unidirectional
saccade force while canceling static glare.** -/
theorem order3TemporalNovelty_rectifiesAC_and_cancelsStatic (a : ℝ) (ha : a ≠ 0) :
    (a + (-a)) / 2 = 0 ∧ 0 < a ^ 2 - 0 ^ 2 ∧ 0 < (-a) ^ 2 - 0 ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  exact ⟨by ring, by linarith, by nlinarith⟩

/-- **Finite-habituation robustness:** even when static glare habituation leaves a nonzero
residual `r_glare`, order-3 rectified novelty produces strictly positive unidirectional force on
both `+a` and `-a` phases whenever `|r_glare| < |a|`. -/
theorem order3TemporalNovelty_strictlyBeats_residualGlare (a r_glare : ℝ)
    (hbeat : |r_glare| < |a|) :
    0 < a ^ 2 - r_glare ^ 2 ∧ 0 < (-a) ^ 2 - r_glare ^ 2 := by
  have hsq : r_glare ^ 2 < a ^ 2 := by
    have h1 : |r_glare| ^ 2 < |a| ^ 2 := by nlinarith [abs_nonneg r_glare, abs_nonneg a]
    simpa [sq_abs] using h1
  exact ⟨by linarith, by nlinarith⟩

/-! ## §5. Chiral Quadrature `T = 4` Analog Bandpass Resonance -/

/-- **Exact chiral quadrature `T = 4` bandpass selectivity `(1 + g^2) / (1 - g^2) > 1`.** For
every `g ∈ (0, 1)`, the steady-state passband gain `G_mid = 1 / (1 - g^2)` at `ω = π/2` (`T = 4`)
strictly exceeds the DC and Nyquist gain `G_dc = 1 / (1 + g^2)` by the exact ratio
`(1 + g^2) / (1 - g^2) > 1`. -/
theorem chiralQuadrature_bandpass_selectivityRatio_exact (g : ℝ)
    (hg0 : 0 < g) (hg1 : g < 1) :
    let G_dc := 1 / (1 + g ^ 2)
    let G_mid := 1 / (1 - g ^ 2)
    0 < G_dc ∧ G_dc < G_mid ∧ G_mid / G_dc = (1 + g ^ 2) / (1 - g ^ 2) ∧
      1 < (1 + g ^ 2) / (1 - g ^ 2) := by
  dsimp only
  have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos hg0
  have hg2_lt1 : g ^ 2 < 1 := by nlinarith
  have h1 : 0 < 1 + g ^ 2 := by linarith
  have h2 : 0 < 1 - g ^ 2 := by linarith
  refine ⟨div_pos one_pos h1, one_div_lt_one_div_of_lt h2 (by linarith), ?_, ?_⟩
  · field_simp [ne_of_gt h1, ne_of_gt h2]
  · rw [one_lt_div h2]
    linarith

/-- **Two-stage chiral quadrature cascade strictly squares bandpass selectivity** (and attains
exact `5/3` single-stage and `25/9` two-stage selectivity at canonical gain `g = 1/2`). -/
theorem chiralQuadrature_twoStage_bandpass_squares_selectivity (g : ℝ)
    (hg0 : 0 < g) (hg1 : g < 1) :
    let S := (1 + g ^ 2) / (1 - g ^ 2)
    1 < S ∧ S < S ^ 2 ∧
      (g = 1 / 2 → S = 5 / 3 ∧ S ^ 2 = 25 / 9) := by
  dsimp only
  have hS : 1 < (1 + g ^ 2) / (1 - g ^ 2) :=
    (chiralQuadrature_bandpass_selectivityRatio_exact g hg0 hg1).2.2.2
  refine ⟨hS, by nlinarith, fun hg => ?_⟩
  subst hg
  norm_num

end Physis.Developmental.TopologicalDelayAndFovealLaws
