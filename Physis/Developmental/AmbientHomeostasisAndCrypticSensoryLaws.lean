import Mathlib

/-!
# Ambient Homeostasis, Divisive vs. Quadratic Scaling & Cryptic Sensory Laws (`AmbientHomeostasisAndCrypticSensoryLaws`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) of five
general analytical laws explaining ambient physical disruption specialization (`Ch2` vs. `Ch4`),
cryptic latent sensory primitives (`C7b`–`C7d`), and ambient-driven organ modularity
(`relic/docs/working/ambient-homeostasis-and-cryptic-sensory-laws-2026-12-17/PLAN.md`):

1. **Interface DC-Drift Compression (`Ch2`) vs. Metabolic Gain-Tide Stiffness (`Ch4`):**
   - `divFull_dcDrift_strictlyMonotone_nonRailing`: linear divisive shunting `x / (gL + x)` preserves
     exact positive Weber-Fechner contrast `gL * s / ((gL + b + s) * (gL + b)) > 0` under arbitrary
     nonnegative DC drift `b ≥ 0` and stays strictly below `1`.
   - `quadDiv_turnover_and_gainTide_quadraticSensitivity`: quadratic divisive shunting
     `x / (gL + x^2)` achieves its unique turnover maximum at `x* = √gL` with zero first-order
     sensitivity to multiplicative gain tides `1 + δ` (exact relative amplitude `1 - δ^2 / (1 + (1 + δ)^2)`).
   - `quadDiv_vs_divFull_gainTide_strictDominance`: for every positive gain tide `δ > 0`, quadratic
     shunting strictly beats linear shunting in relative gain-tide invariance:
     `δ^2 / (1 + (1 + δ)^2) < δ / (2 + δ)`.
   - `quadDiv_largeDrift_contrastInversion`: beyond turnover `b ≥ √gL`, quadratic shunting strictly
     inverts contrast `(b + s) / (gL + (b + s)^2) < b / (gL + b^2)`, explaining why `div_full`
     protects the exposed skin (`Ch2`) while `quad_div` stabilizes the deep core (`Ch4`).

2. **Quarter-Wave Chiral Sub-Noise Resonance (`C7b`):**
   - `chiralQuarterWave_exactResonance_and_selectivity` &
     `chiralQuarterWave_dcNyquist_selectivityMonotone`: the 2-site damped chiral resonator
     `(x', y') = (ρ y + u, -ρ x)` has squared transfer gain `1 / (1 + 2 ρ^2 cos(2ω) + ρ^4)`,
     strictly peaking at the `T = 4` quarter-wave frequency `ω = π / 2` with exact selectivity ratio
     `1 + 2 ρ^2 (1 + cos(2ω)) / (1 - ρ^2)^2`, monotonically diverging at DC/Nyquist as `ρ → 1⁻`.

3. **All-Positive Order-3 White-Noise Stereopsis (`C7c`):**
   - `order3Stereopsis_laggedWhiteNoise_signedSeparation`: multiplying a 1-tick delayed relay `c * u`
     against `±u` produces strictly opposite signs with exact gap `2 c u^2`.

4. **All-Positive Bifurcation Interoception (`C7d`):**
   - `suprathreshInteroceptor_saddleNodeBifurcation`: exact saddle-node bifurcation at
     `g_crit = gL + 2θ + 2√(θ(gL + θ))` for `z ↦ g (z - θ) / (gL + z)` under zero external drive —
     strict sub-critical quiescence (`< z` for all `z > θ`) below `g_crit` vs. an explicit positive
     fixed point `z* > θ` above `g_crit`.

5. **Ambient Organ Separation vs. Wiener-Insulated Internal Bridge:**
   - `ambientCrosstalk_zeroBridge_strictlyMinimizesVariance`: when no internal signal transfer is
     required, severing the inter-organ bridge (`κ = 0`) strictly minimizes noise variance and
     strictly maximizes SNR.
   - `forcedInternalBridge_wienerOptimalAttenuation`: when internal coupling `c > 0` is required
     under ambient noise `σE > 0`, MSE is uniquely minimized at `κ* = c PE / (PE + σE^2) ∈ (0, c)`.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Physis.Developmental.AmbientHomeostasisAndCrypticSensoryLaws

/-! ## §1. Interface DC-Drift Compression (`Ch2`) vs. Metabolic Gain-Tide Stiffness (`Ch4`) -/

/-- **Linear divisive DC-drift compression (`Ch2`):** under `x ↦ x / (gL + x)`, arbitrary
nonnegative DC drift `b ≥ 0` preserves exact positive Weber-Fechner contrast and never rails. -/
theorem divFull_dcDrift_strictlyMonotone_nonRailing (gL b s : ℝ)
    (hgL : 0 < gL) (hb : 0 ≤ b) (hs : 0 < s) :
    (b + s) / (gL + (b + s)) - b / (gL + b) = gL * s / ((gL + b + s) * (gL + b)) ∧
    0 < (b + s) / (gL + (b + s)) - b / (gL + b) ∧
    (b + s) / (gL + (b + s)) < 1 := by
  have hd1 : 0 < gL + b := by linarith
  have hd2 : 0 < gL + (b + s) := by linarith
  have hEq : (b + s) / (gL + (b + s)) - b / (gL + b) = gL * s / ((gL + b + s) * (gL + b)) := by
    have hd3 : gL + b + s ≠ 0 := by linarith
    have hd1' : gL + b ≠ 0 := ne_of_gt hd1
    have hd2' : gL + (b + s) ≠ 0 := ne_of_gt hd2
    field_simp
    ring
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    exact div_pos (mul_pos hgL hs) (mul_pos (by linarith) hd1)
  · rw [div_lt_one hd2]
    linarith

/-- **Quadratic shunting turnover & zero first-order gain-tide sensitivity (`Ch4`):**
`f₂(x) = x / (gL + x^2)` attains its unique global maximum at `x* = √gL`, and multiplicative gain
perturbations `(1 + δ) √gL` deviate only quadratically as `1 - δ^2 / (1 + (1 + δ)^2)`. -/
theorem quadDiv_turnover_and_gainTide_quadraticSensitivity (gL x δ : ℝ)
    (hgL : 0 < gL) :
    (Real.sqrt gL / (gL + (Real.sqrt gL) ^ 2) - x / (gL + x ^ 2) =
      (x - Real.sqrt gL) ^ 2 / (2 * Real.sqrt gL * (gL + x ^ 2))) ∧
    ((1 + δ) * Real.sqrt gL / (gL + ((1 + δ) * Real.sqrt gL) ^ 2)) /
      (Real.sqrt gL / (gL + (Real.sqrt gL) ^ 2)) =
      1 - δ ^ 2 / (1 + (1 + δ) ^ 2) := by
  set r := Real.sqrt gL
  have hs : 0 < r := Real.sqrt_pos.mpr hgL
  have hs2 : r ^ 2 = gL := Real.sq_sqrt (le_of_lt hgL)
  have hdenx : 0 < gL + x ^ 2 := by nlinarith [sq_nonneg x]
  have hden1 : 0 < 1 + (1 + δ) ^ 2 := by nlinarith [sq_nonneg (1 + δ)]
  have hden2 : 0 < gL + ((1 + δ) * r) ^ 2 := by nlinarith [sq_nonneg ((1 + δ) * r)]
  have hden0 : 0 < gL + r ^ 2 := by nlinarith
  constructor
  · have h1 : gL + r ^ 2 ≠ 0 := ne_of_gt hden0
    have h2 : gL + x ^ 2 ≠ 0 := ne_of_gt hdenx
    have h3 : 2 * r * (gL + x ^ 2) ≠ 0 := ne_of_gt (mul_pos (by linarith) hdenx)
    field_simp
    rw [← hs2]
    ring
  · have h1 : gL + ((1 + δ) * r) ^ 2 ≠ 0 := ne_of_gt hden2
    have h2 : gL + r ^ 2 ≠ 0 := ne_of_gt hden0
    have h3 : 1 + (1 + δ) ^ 2 ≠ 0 := ne_of_gt hden1
    have hsne : r ≠ 0 := ne_of_gt hs
    have h4 : r / (gL + r ^ 2) ≠ 0 := div_ne_zero hsne h2
    field_simp
    rw [← hs2]
    ring

/-- **Strict gain-tide dominance of `quad_div` over `div_full`:** for every positive gain tide
`δ > 0`, the relative amplitude deviation of quadratic shunting at turnover is strictly smaller
than that of linear shunting at half-saturation. -/
theorem quadDiv_vs_divFull_gainTide_strictDominance (δ : ℝ) (hδ : 0 < δ) :
    δ ^ 2 / (1 + (1 + δ) ^ 2) < δ / (2 + δ) := by
  have hd1 : 0 < 1 + (1 + δ) ^ 2 := by nlinarith [sq_nonneg (1 + δ)]
  have hd2 : 0 < 2 + δ := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- **Large DC-drift contrast inversion of `quad_div` (`Ch2` failure mechanism):** once additive
bias exceeds turnover `b ≥ √gL`, quadratic shunting strictly inverts incremental contrast. -/
theorem quadDiv_largeDrift_contrastInversion (gL b s : ℝ)
    (hgL : 0 < gL) (hb : Real.sqrt gL ≤ b) (hs : 0 < s) :
    (b + s) / (gL + (b + s) ^ 2) < b / (gL + b ^ 2) := by
  have hs0 : 0 < Real.sqrt gL := Real.sqrt_pos.mpr hgL
  have hb0 : 0 < b := lt_of_lt_of_le hs0 hb
  have hb2 : gL ≤ b ^ 2 := by
    have hsq : (Real.sqrt gL) ^ 2 = gL := Real.sq_sqrt (le_of_lt hgL)
    nlinarith
  have hd1 : 0 < gL + (b + s) ^ 2 := by nlinarith [sq_nonneg (b + s)]
  have hd2 : 0 < gL + b ^ 2 := by nlinarith [sq_nonneg b]
  rw [div_lt_div_iff₀ hd1 hd2]
  have hpos : 0 < s * (b ^ 2 - gL + b * s) := mul_pos hs (by nlinarith)
  linarith

/-! ## §2. Quarter-Wave Chiral Sub-Noise Resonance (`C7b`) -/

/-- **Quarter-wave chiral resonance & exact broadband selectivity (`C7b`):** the 2-site damped
chiral resonator `(x', y') = (ρ y + u, -ρ x)` has squared transfer gain
`1 / (1 + 2 ρ^2 cos(2ω) + ρ^4)`, strictly maximized at `T = 4` (`cos(2ω) = -1`) with exact
selectivity ratio `1 + 2 ρ^2 (1 + cos(2ω)) / (1 - ρ^2)^2`. -/
theorem chiralQuarterWave_exactResonance_and_selectivity (ρ ω : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hω : -1 < Real.cos (2 * ω)) :
    (1 / (1 + 2 * ρ ^ 2 * Real.cos (2 * ω) + ρ ^ 4) < 1 / (1 - ρ ^ 2) ^ 2) ∧
    (1 / (1 - ρ ^ 2) ^ 2) / (1 / (1 + 2 * ρ ^ 2 * Real.cos (2 * ω) + ρ ^ 4)) =
      1 + 2 * ρ ^ 2 * (1 + Real.cos (2 * ω)) / (1 - ρ ^ 2) ^ 2 := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have hdPeak : 0 < (1 - ρ ^ 2) ^ 2 := sq_pos_of_pos h1m
  have hextra : 0 < 2 * ρ ^ 2 * (1 + Real.cos (2 * ω)) := mul_pos (by linarith) (by linarith)
  have hdecomp :
      1 + 2 * ρ ^ 2 * Real.cos (2 * ω) + ρ ^ 4 =
        (1 - ρ ^ 2) ^ 2 + 2 * ρ ^ 2 * (1 + Real.cos (2 * ω)) := by ring
  have hdOff : 0 < 1 + 2 * ρ ^ 2 * Real.cos (2 * ω) + ρ ^ 4 := by linarith
  constructor
  · rw [div_lt_div_iff₀ hdOff hdPeak]
    linarith
  · have hne1 : (1 - ρ ^ 2) ^ 2 ≠ 0 := ne_of_gt hdPeak
    have hne2 : 1 + 2 * ρ ^ 2 * Real.cos (2 * ω) + ρ ^ 4 ≠ 0 := ne_of_gt hdOff
    field_simp
    ring

/-- **Monotone DC/Nyquist selectivity sharpening:** increasing chiral feedback `0 < ρ1 < ρ2 < 1`
strictly increases quarter-wave-to-DC/Nyquist squared selectivity `((1 + ρ^2) / (1 - ρ^2))^2`. -/
theorem chiralQuarterWave_dcNyquist_selectivityMonotone (ρ1 ρ2 : ℝ)
    (h1 : 0 < ρ1) (h12 : ρ1 < ρ2) (h2 : ρ2 < 1) :
    ((1 + ρ1 ^ 2) / (1 - ρ1 ^ 2)) ^ 2 < ((1 + ρ2 ^ 2) / (1 - ρ2 ^ 2)) ^ 2 := by
  have hd1 : 0 < 1 - ρ1 ^ 2 := by nlinarith
  have hd2 : 0 < 1 - ρ2 ^ 2 := by nlinarith
  have hq1 : 0 < (1 + ρ1 ^ 2) / (1 - ρ1 ^ 2) := div_pos (by nlinarith) hd1
  have hq2 : 0 < (1 + ρ2 ^ 2) / (1 - ρ2 ^ 2) := div_pos (by nlinarith) hd2
  have hlt : (1 + ρ1 ^ 2) / (1 - ρ1 ^ 2) < (1 + ρ2 ^ 2) / (1 - ρ2 ^ 2) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  nlinarith

/-! ## §3. All-Positive Order-3 White-Noise Stereopsis (`C7c`) -/

/-- **Lagged white-noise stereopsis separation (`C7c`):** multiplying a 1-tick delayed relay
`c * u` against `±u` cleanly separates positive and negative stereo lag with exact gap `2 c u^2`. -/
theorem order3Stereopsis_laggedWhiteNoise_signedSeparation (c u : ℝ)
    (hc : 0 < c) (hu : u ≠ 0) :
    0 < (c * u) * u ∧ (c * u) * (-u) < 0 ∧ (c * u) * u - (c * u) * (-u) = 2 * c * u ^ 2 := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · ring

/-! ## §4. All-Positive Bifurcation Interoception (`C7d`) -/

/-- **Exact saddle-node bifurcation of the suprathreshold interoceptor (`C7d`):** under zero
external drive, the threshold shunting loop `z ↦ g (z - θ) / (gL + z)` is strictly contracting on
`(θ, ∞)` whenever `0 < g_warm < g_crit := gL + 2θ + 2√(θ(gL + θ))`, and admits an explicit positive
fixed point `z* > θ` whenever `g_cold > g_crit`. -/
theorem suprathreshInteroceptor_saddleNodeBifurcation (gL θ g_warm g_cold : ℝ)
    (hgL : 0 < gL) (hθ : 0 < θ) (hw0 : 0 < g_warm)
    (hw : g_warm < gL + 2 * θ + 2 * Real.sqrt (θ * (gL + θ)))
    (hc : gL + 2 * θ + 2 * Real.sqrt (θ * (gL + θ)) < g_cold) :
    (∀ z : ℝ, θ < z → g_warm * (z - θ) / (gL + z) < z) ∧
    (∃ z : ℝ, θ < z ∧ g_cold * (z - θ) / (gL + z) = z) := by
  have hrad : 0 < θ * (gL + θ) := mul_pos hθ (by linarith)
  have hsq : (Real.sqrt (θ * (gL + θ))) ^ 2 = θ * (gL + θ) := Real.sq_sqrt (le_of_lt hrad)
  have hsr : 0 < Real.sqrt (θ * (gL + θ)) := Real.sqrt_pos.mpr hrad
  constructor
  · intro z hz
    have hden : 0 < gL + z := by linarith
    rw [div_lt_iff₀ hden]
    by_cases hle : g_warm ≤ gL
    · nlinarith
    · push Not at hle
      have hθlt : θ < Real.sqrt (θ * (gL + θ)) := by
        have h1 : θ ^ 2 < (Real.sqrt (θ * (gL + θ))) ^ 2 := by nlinarith
        nlinarith
      have hlow : -(2 * Real.sqrt (θ * (gL + θ))) < g_warm - gL - 2 * θ := by linarith
      have hhigh : g_warm - gL - 2 * θ < 2 * Real.sqrt (θ * (gL + θ)) := by linarith
      have hdisc : (g_warm - gL) ^ 2 < 4 * g_warm * θ := by
        have hsqlt : (g_warm - gL - 2 * θ) ^ 2 < (2 * Real.sqrt (θ * (gL + θ))) ^ 2 := by
          nlinarith
        nlinarith
      nlinarith [sq_nonneg (2 * z + (gL - g_warm))]
  · have hpos_diff : 0 < g_cold - gL - 2 * θ := by linarith
    have hdisc_pos : 0 < (g_cold - gL) ^ 2 - 4 * g_cold * θ := by
      have hsqgt : (2 * Real.sqrt (θ * (gL + θ))) ^ 2 < (g_cold - gL - 2 * θ) ^ 2 := by
        nlinarith
      nlinarith
    set Δ := (g_cold - gL) ^ 2 - 4 * g_cold * θ
    have hΔsq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hΔpos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hdisc_pos
    refine ⟨((g_cold - gL) + Real.sqrt Δ) / 2, ?_, ?_⟩
    · linarith
    · have hden : gL + ((g_cold - gL) + Real.sqrt Δ) / 2 ≠ 0 := by linarith
      rw [div_eq_iff hden]
      nlinarith [hΔsq]

/-! ## §5. Ambient Organ Separation vs. Wiener-Insulated Internal Bridge -/

/-- **Ambient noise drives automatic organ separation:** when no internal eye-to-brain signal is
required, severing the inter-organ bridge (`κ = 0`) strictly lowers noise variance and strictly
increases signal-to-noise ratio. -/
theorem ambientCrosstalk_zeroBridge_strictlyMinimizesVariance (S σB σE κ : ℝ)
    (hS : S ≠ 0) (hσB : 0 < σB) (hσE : 0 < σE) (hκ : κ ≠ 0) :
    σB ^ 2 < σB ^ 2 + κ ^ 2 * σE ^ 2 ∧
    S ^ 2 / (σB ^ 2 + κ ^ 2 * σE ^ 2) < S ^ 2 / σB ^ 2 := by
  have hB2 : 0 < σB ^ 2 := sq_pos_of_pos hσB
  have hE2 : 0 < σE ^ 2 := sq_pos_of_pos hσE
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  have hS2 : 0 < S ^ 2 := sq_pos_of_ne_zero hS
  have hadd : 0 < κ ^ 2 * σE ^ 2 := mul_pos hκ2 hE2
  have htot : 0 < σB ^ 2 + κ ^ 2 * σE ^ 2 := by linarith
  constructor
  · linarith
  · rw [div_lt_div_iff₀ htot hB2]
    nlinarith

/-- **Wiener-insulated internal bridge law:** when internal cross-organ coupling `c > 0` is
required under signal power `PE > 0` and ambient noise `σE > 0`, total MSE is uniquely minimized at
the strictly attenuated nonzero bridge gain `κ* = c PE / (PE + σE^2) ∈ (0, c)`. -/
theorem forcedInternalBridge_wienerOptimalAttenuation (c PE σE κ : ℝ)
    (hc : 0 < c) (hPE : 0 < PE) (hσE : 0 < σE) :
    let κStar := c * PE / (PE + σE ^ 2)
    (0 < κStar ∧ κStar < c) ∧
    ((κ - c) ^ 2 * PE + κ ^ 2 * σE ^ 2 =
      (κStar - c) ^ 2 * PE + κStar ^ 2 * σE ^ 2 + (PE + σE ^ 2) * (κ - κStar) ^ 2) := by
  dsimp only
  have hE2 : 0 < σE ^ 2 := sq_pos_of_pos hσE
  have hden : 0 < PE + σE ^ 2 := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact div_pos (mul_pos hc hPE) hden
  · rw [div_lt_iff₀ hden]
    nlinarith
  · have hne : PE + σE ^ 2 ≠ 0 := ne_of_gt hden
    field_simp
    ring

end Physis.Developmental.AmbientHomeostasisAndCrypticSensoryLaws
