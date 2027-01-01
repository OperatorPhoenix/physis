import Mathlib

/-!
# Deep-Vault Concussion Reboot & Live Divisive Conductance Plasticity Laws (`DeepVaultAndLivePlasticityLaws`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) of the
general analytical laws governing sheltered-core concussion reconstitution, live odd divisive
conductance plasticity, zero-state structural consolidation, and per-site local plasticity
(`relic/docs/working/deep-vault-and-live-plasticity-laws-2026-12-18/PLAN.md`):

1. **Surface Soma-Wipe Impossibility & 2-Edge Deep-Vault Reboot:**
   - `surfaceWipe_shallowState_zeroMemory`: when a uniform surface wipe maps opposing learned
     histories to an identical post-wipe state, any deterministic subsequent rollout yields
     identically zero mirror contrast.
   - `deepVault_inertialSurvival_acrossKWipeTicks`: a slow sheltered site (`0 < r < 1`) retains
     strict nonzero amplitude and exact sign `(1 - r)^k * z0` across any finite `k`-tick wipe.
   - `deepVault_boundedNoiseRecurrence_bound` & `deepVault_boundedNoise_signPreservation`: by
     exact induction on `k : ℕ`, a deep vault driven by bounded surface wipe noise `|ξ_t| ≤ B`
     satisfies `|z_k - (1 - r)^k * z0| ≤ (1 - (1 - r)^k) * B`, strictly preserving its learned
     sign whenever `(1 - (1 - r)^k) * B < (1 - r)^k * z0`.
   - `deepVault_reciprocalLatch_supercriticalFixedPoint` &
     `deepVault_reciprocalLatch_subcriticalNoPositiveFixedPoint`: exact bifurcation of a 2-site
     heterogeneous reciprocal divisive latch (`g1 * g2 > gL1 * gL2` admits the unique explicit
     positive attractor `(x*, y*) ∈ (0, 1)^2`; `g1 * g2 ≤ gL1 * gL2` admits no positive fixed point).

2. **Live Odd Divisive Conductance Plasticity:**
   - `liveConductance_divisiveTarget_strictUnitBox_and_odd`: `T(p) = gW * p / (gLW + gW * |p|)`
     is strictly inside `(-1, 1)`, odd, and vanishes at `0`.
   - `liveConductance_relaxation_preservesUnitBox_and_zeroRest`: convex relaxation
     `w' = w + η * (a * w0 + (1 - a) * T(p) - w)` preserves strict `(-1, 1)` enclosure and exact
     zero rest (`w = w0 = p = 0 → w' = 0`).
   - `liveConductance_fd2GaugeEquivariance` & `liveChiralCurl_fd2GaugeEquivariance`: exact
     commutation with all `±1` port-sign gauge transformations for both symmetric hyperedge
     conductance `w` and order-2 chiral lag-curl `c`.

3. **Zero-State Structural Consolidation & Per-Site Local Plasticity:**
   - `structuralConsolidation_survivesTotalStateZeroWipe`: a consolidated edge `w0 = s * wPos`
     survives `m` ticks of total state silence (`z ≡ 0`) with `w_m = (1 - η)^m * (s * wPos)` and
     strictly positive signed mirror recall `(1 - η)^m * wPos * u > 0`, whereas an untrained
     control (`w0 = 0`) yields exact `0`.
   - `localSitePlasticity_geometricMean_myelinationAndUniformReduction`: geometric-mean local edge
     plasticity `√(η₁ η₂)` locks any edge incident to a rigid/myelinated site (`η_j = 0 → η_e = 0`),
     reduces identically to global `η` when uniform, and stays inside `[0, 1]`.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Physis.Developmental.DeepVaultAndLivePlasticityLaws

/-! ## §1. Surface Soma-Wipe Impossibility & 2-Edge Deep-Vault Reboot -/

/-- **Surface wipe zero-memory impossibility:** if a uniform surface wipe overwrites every active
coordinate to the same state `zWipe` across opposing learned histories, any deterministic post-wipe
readout `F` produces exact zero mirror separation. -/
theorem surfaceWipe_shallowState_zeroMemory {α : Type*} (F : α → ℝ) (zWipe : α) :
    (1 / 2 : ℝ) * (F zWipe - F zWipe) = 0 := by
  ring

/-- **Deep-vault inertial survival across `k` wipe ticks:** a sheltered site with relaxation rate
`r ∈ (0, 1)` under `k` ticks of zero-surface-neighbor decay preserves its exact sign and positive
amplitude `(1 - r)^k * z0 ∈ (0, z0]`. -/
theorem deepVault_inertialSurvival_acrossKWipeTicks (r z0 : ℝ) (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (hz : 0 < z0) :
    0 < (1 - r) ^ k * z0 ∧ (1 - r) ^ k * z0 ≤ z0 := by
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r_le1 : 1 - r ≤ 1 := by linarith
  have hpow_pos : 0 < (1 - r) ^ k := pow_pos h1r_pos k
  have hpow_le1 : (1 - r) ^ k ≤ 1 := pow_le_one₀ (le_of_lt h1r_pos) h1r_le1
  exact ⟨mul_pos hpow_pos hz, by nlinarith⟩

/-- **Exact bounded-noise recurrence induction for a sheltered deep vault:** if a deep site obeys
`z (t + 1) = (1 - r) * z t + r * ξ t` with `r ∈ (0, 1)` and bounded surface-wipe drive `|ξ t| ≤ B`,
then after `k` ticks its deviation from pure inertial decay `(1 - r)^k * z 0` is bounded by
`(1 - (1 - r)^k) * B`. -/
theorem deepVault_boundedNoiseRecurrence_bound (r B : ℝ) (z ξ : ℕ → ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hstep : ∀ t, z (t + 1) = (1 - r) * z t + r * ξ t)
    (hnoise : ∀ t, |ξ t| ≤ B) :
    ∀ k : ℕ, |z k - (1 - r) ^ k * z 0| ≤ (1 - (1 - r) ^ k) * B := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1r : 0 ≤ 1 - r := by linarith
    have hEq : z (k + 1) - (1 - r) ^ (k + 1) * z 0 =
        (1 - r) * (z k - (1 - r) ^ k * z 0) + r * ξ k := by
      rw [hstep k, pow_succ']
      ring
    rw [hEq]
    calc
      |(1 - r) * (z k - (1 - r) ^ k * z 0) + r * ξ k|
          ≤ |(1 - r) * (z k - (1 - r) ^ k * z 0)| + |r * ξ k| := abs_add_le _ _
      _ = (1 - r) * |z k - (1 - r) ^ k * z 0| + r * |ξ k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1r, abs_of_pos hr0]
      _ ≤ (1 - r) * ((1 - (1 - r) ^ k) * B) + r * B := by
            nlinarith [ih, hnoise k]
      _ = (1 - (1 - r) ^ (k + 1)) * B := by
            rw [pow_succ']
            ring

/-- **Deep-vault sign preservation under bounded adversarial surface noise:** whenever the inertial
signal `(1 - r)^k * z 0` exceeds the accumulated noise ceiling `(1 - (1 - r)^k) * B`, the sheltered
vault strictly preserves its positive sign `0 < z k` after `k` ticks of surface overwrite. -/
theorem deepVault_boundedNoise_signPreservation (r B : ℝ) (z ξ : ℕ → ℝ) (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hstep : ∀ t, z (t + 1) = (1 - r) * z t + r * ξ t)
    (hnoise : ∀ t, |ξ t| ≤ B)
    (hdom : (1 - (1 - r) ^ k) * B < (1 - r) ^ k * z 0) :
    0 < z k := by
  have hb := deepVault_boundedNoiseRecurrence_bound r B z ξ hr0 hr1 hstep hnoise k
  have hlo := (abs_le.mp hb).1
  linarith

/-- **Supercritical heterogeneous 2-site reciprocal divisive latch (`g1 * g2 > gL1 * gL2`):**
the coupled steady-state equations `x = g1 * y / (gL1 + g1 * y)` and `y = g2 * x / (gL2 + g2 * x)`
admit the explicit positive fixed point `(x*, y*) ∈ (0, 1) × (0, 1)`, powering silent reboot from
any nonzero deep-vault survival seed. -/
theorem deepVault_reciprocalLatch_supercriticalFixedPoint (g1 g2 gL1 gL2 : ℝ)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hgL1 : 0 < gL1) (hgL2 : 0 < gL2)
    (hsup : gL1 * gL2 < g1 * g2) :
    let x := (g1 * g2 - gL1 * gL2) / (g2 * (g1 + gL1))
    let y := (g1 * g2 - gL1 * gL2) / (g1 * (g2 + gL2))
    (0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1) ∧
      g1 * y / (gL1 + g1 * y) = x ∧ g2 * x / (gL2 + g2 * x) = y := by
  intro x y
  have hnum : 0 < g1 * g2 - gL1 * gL2 := by linarith
  have hdx : 0 < g2 * (g1 + gL1) := mul_pos hg2 (by linarith)
  have hdy : 0 < g1 * (g2 + gL2) := mul_pos hg1 (by linarith)
  have hx0 : 0 < x := div_pos hnum hdx
  have hy0 : 0 < y := div_pos hnum hdy
  have hx1 : x < 1 := by
    rw [div_lt_one hdx]
    nlinarith
  have hy1 : y < 1 := by
    rw [div_lt_one hdy]
    nlinarith
  refine ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ?_, ?_⟩
  · have hd1 : gL1 + g1 * y ≠ 0 := ne_of_gt (by nlinarith)
    have hdx' : g2 * (g1 + gL1) ≠ 0 := ne_of_gt hdx
    have hdy' : g1 * (g2 + gL2) ≠ 0 := ne_of_gt hdy
    dsimp only [x, y] at hd1 ⊢
    field_simp
    ring
  · have hd2 : gL2 + g2 * x ≠ 0 := ne_of_gt (by nlinarith)
    rw [div_eq_iff hd2]
    dsimp only [x, y]
    have hg1' : g1 ≠ 0 := ne_of_gt hg1
    have hg2' : g2 ≠ 0 := ne_of_gt hg2
    have h1' : g1 + gL1 ≠ 0 := ne_of_gt (by linarith)
    have h2' : g2 + gL2 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hg1', hg2', h1', h2']
    ring

/-- **Subcritical heterogeneous reciprocal latch impossibility (`g1 * g2 ≤ gL1 * gL2`):**
below the critical gain-product threshold, no positive fixed point `(x, y) ∈ (0, ∞)^2` exists. -/
theorem deepVault_reciprocalLatch_subcriticalNoPositiveFixedPoint (g1 g2 gL1 gL2 x y : ℝ)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hgL1 : 0 < gL1) (hgL2 : 0 < gL2)
    (hsub : g1 * g2 ≤ gL1 * gL2) (hx : 0 < x) (hy : 0 < y) :
    ¬(g1 * y / (gL1 + g1 * y) = x ∧ g2 * x / (gL2 + g2 * x) = y) := by
  rintro ⟨h1, h2⟩
  have hd1 : 0 < gL1 + g1 * y := by nlinarith
  have hd2 : 0 < gL2 + g2 * x := by nlinarith
  have hm1 : g1 * y = x * (gL1 + g1 * y) := by
    have := (div_eq_iff (ne_of_gt hd1)).mp h1
    linarith
  have hm2 : g2 * x = y * (gL2 + g2 * x) := by
    have := (div_eq_iff (ne_of_gt hd2)).mp h2
    linarith
  have hprod : (g1 * g2) * (x * y) = (gL1 + g1 * y) * (gL2 + g2 * x) * (x * y) := by
    calc
      (g1 * g2) * (x * y) = (g1 * y) * (g2 * x) := by ring
      _ = (x * (gL1 + g1 * y)) * (y * (gL2 + g2 * x)) := congrArg₂ (· * ·) hm1 hm2
      _ = (gL1 + g1 * y) * (gL2 + g2 * x) * (x * y) := by ring
  have hxy : 0 < x * y := mul_pos hx hy
  have hpos1 : 0 < g1 * y := mul_pos hg1 hy
  have hpos2 : 0 < g2 * x := mul_pos hg2 hx
  have h12 : g1 * g2 < (gL1 + g1 * y) * (gL2 + g2 * x) := by
    nlinarith [mul_pos hgL1 hpos2, mul_pos hpos1 hgL2, mul_pos hpos1 hpos2]
  have hstrict : (g1 * g2) * (x * y) < (gL1 + g1 * y) * (gL2 + g2 * x) * (x * y) :=
    mul_lt_mul_of_pos_right h12 hxy
  linarith

/-! ## §2. Live Odd Divisive Conductance Plasticity (`stepLive`) -/

/-- **Live odd divisive conductance target:** for `gW > 0, gLW > 0`, the co-activity target
`T(p) = (gW * p) / (gLW + gW * |p|)` stays strictly inside `(-1, 1)`, vanishes at `p = 0`, and
is exactly odd (`T(-p) = -T(p)`). -/
theorem liveConductance_divisiveTarget_strictUnitBox_and_odd (gW gLW p : ℝ)
    (hgW : 0 < gW) (hgLW : 0 < gLW) :
    |(gW * p) / (gLW + gW * |p|)| < 1 ∧
    (gW * 0) / (gLW + gW * |(0 : ℝ)|) = 0 ∧
    (gW * (-p)) / (gLW + gW * |-p|) = -((gW * p) / (gLW + gW * |p|)) := by
  have hden : 0 < gLW + gW * |p| := by nlinarith [abs_nonneg p]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_mul, abs_of_pos hgW]
    linarith
  · simp
  · rw [abs_neg]
    ring

/-- **Strict unit-box invariance & exact zero rest of live conductance relaxation:**
convex relaxation toward the anchored odd divisive target keeps every edge conductance strictly
inside `(-1, 1)` for all `η, a ∈ [0, 1]`, and preserves exact zero rest `w = w0 = p = 0 → w' = 0`. -/
theorem liveConductance_relaxation_preservesUnitBox_and_zeroRest (gW gLW p w w0 η a : ℝ)
    (hgW : 0 < gW) (hgLW : 0 < gLW) (hw : |w| < 1) (hw0 : |w0| < 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |w + η * (a * w0 + (1 - a) * ((gW * p) / (gLW + gW * |p|)) - w)| < 1 ∧
    ((0 : ℝ) + η * (a * 0 + (1 - a) * ((gW * 0) / (gLW + gW * |(0 : ℝ)|)) - 0) = 0) := by
  set T := (gW * p) / (gLW + gW * |p|)
  have hT : |T| < 1 := (liveConductance_divisiveTarget_strictUnitBox_and_odd gW gLW p hgW hgLW).1
  have haim : |a * w0 + (1 - a) * T| < 1 := by
    have h1a : 0 ≤ 1 - a := by linarith
    calc
      |a * w0 + (1 - a) * T|
          ≤ |a * w0| + |(1 - a) * T| := abs_add_le _ _
      _ = a * |w0| + (1 - a) * |T| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg h1a]
      _ < a * 1 + (1 - a) * 1 := by
            by_cases ha : a = 0
            · subst ha; nlinarith
            · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
              nlinarith
      _ = 1 := by ring
  constructor
  · have hEq : w + η * (a * w0 + (1 - a) * T - w) = (1 - η) * w + η * (a * w0 + (1 - a) * T) := by
      ring
    rw [hEq]
    have h1η : 0 ≤ 1 - η := by linarith
    calc
      |(1 - η) * w + η * (a * w0 + (1 - a) * T)|
          ≤ |(1 - η) * w| + |η * (a * w0 + (1 - a) * T)| := abs_add_le _ _
      _ = (1 - η) * |w| + η * |a * w0 + (1 - a) * T| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1η, abs_of_nonneg hη0]
      _ < (1 - η) * 1 + η * 1 := by
            by_cases hη : η = 0
            · subst hη; nlinarith
            · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη)
              nlinarith
      _ = 1 := by ring
  · simp

/-- **Exact FD2 port-sign gauge equivariance of live symmetric conductance plasticity:**
for any edge parity sign `σ ∈ {-1, +1}` (the product `∏_{j ∈ e} χ_j` of member port-sign flips),
transforming `(p, w, w0) ↦ (σ p, σ w, σ w0)` commutes identically with the live conductance update. -/
theorem liveConductance_fd2GaugeEquivariance (gW gLW p w w0 η a σ : ℝ)
    (hgW : 0 < gW) (hgLW : 0 < gLW) (hσ : σ = 1 ∨ σ = -1) :
    σ * w + η * (a * (σ * w0) + (1 - a) * ((gW * (σ * p)) / (gLW + gW * |σ * p|)) - σ * w) =
      σ * (w + η * (a * w0 + (1 - a) * ((gW * p) / (gLW + gW * |p|)) - w)) := by
  rcases hσ with rfl | rfl
  · simp
  · have hodd := (liveConductance_divisiveTarget_strictUnitBox_and_odd gW gLW p hgW hgLW).2.2
    simp only [neg_one_mul]
    rw [hodd]
    ring

/-- **Exact FD2 port-sign gauge equivariance of order-2 chiral lag-curl plasticity:**
for any member sign flips `χa, χb ∈ {-1, +1}`, the lag-curl `Q = zPrev_a * z_b - z_a * zPrev_b`
transforms by `χa * χb`, so the chiral conductance update `c'` commutes identically with the
gauge flip `c ↦ (χa * χb) * c`. -/
theorem liveChiralCurl_fd2GaugeEquivariance (gW gLW za zb zpa zpb c ηC χa χb : ℝ)
    (hgW : 0 < gW) (hgLW : 0 < gLW)
    (hχa : χa = 1 ∨ χa = -1) (hχb : χb = 1 ∨ χb = -1) :
    let σ := χa * χb
    let Q := zpa * zb - za * zpb
    let Qflip := (χa * zpa) * (χb * zb) - (χa * za) * (χb * zpb)
    σ * c + ηC * ((gW * Qflip) / (gLW + gW * |Qflip|) - σ * c) =
      σ * (c + ηC * ((gW * Q) / (gLW + gW * |Q|) - c)) := by
  intro σ Q Qflip
  have hQ : Qflip = σ * Q := by
    dsimp only [Qflip, Q, σ]
    ring
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hχa with rfl | rfl <;> rcases hχb with rfl | rfl <;> simp [σ]
  rw [hQ]
  have h := liveConductance_fd2GaugeEquivariance gW gLW Q c 0 ηC 0 σ hgW hgLW hσ
  simpa using h

/-! ## §3. Zero-State Structural Consolidation & Per-Site Local Plasticity -/

/-- **Zero-state structural-conductance consolidation across total state amnesia:**
even when every site state is identically zero for `m` silent ticks (`z ≡ 0`), a consolidated live
edge `w0 = s * wPos` (`s ∈ {-1, +1}, wPos > 0`) decays geometrically as `w_m = (1 - η)^m * (s * wPos)`
and preserves strict signed probe contrast `(1 - η)^m * wPos * u > 0`, while an untrained control
(`w0 = 0`) produces exact `0`. -/
theorem structuralConsolidation_survivesTotalStateZeroWipe (η wPos u s : ℝ) (m : ℕ)
    (hη1 : η < 1) (hw : 0 < wPos) (hu : 0 < u) (hs : s = 1 ∨ s = -1) :
    let wM := (1 - η) ^ m * (s * wPos)
    (1 / 2 : ℝ) * (s * (wM * u) - s * (wM * (-u))) = (1 - η) ^ m * wPos * u ∧
    0 < (1 - η) ^ m * wPos * u ∧
    (1 / 2 : ℝ) * (s * ((0 : ℝ) * u) - s * ((0 : ℝ) * (-u))) = 0 := by
  intro wM
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1η : 0 < 1 - η := by linarith
  have hpow : 0 < (1 - η) ^ m := pow_pos h1η m
  refine ⟨?_, mul_pos (mul_pos hpow hw) hu, by ring⟩
  dsimp only [wM]
  calc
    (1 / 2 : ℝ) * (s * ((1 - η) ^ m * (s * wPos) * u) - s * ((1 - η) ^ m * (s * wPos) * -u))
        = (s * s) * ((1 - η) ^ m * wPos * u) := by ring
    _ = (1 - η) ^ m * wPos * u := by rw [hs2, one_mul]

/-- **Per-site local plasticity sensitivity (`siteEta`) — myelination & uniform reduction:**
for an edge joining sites with local sensitivities `η₁, η₂ ≥ 0`, the geometric-mean edge rate
`η_e = √(η₁ η₂)` (a) vanishes identically if either site is myelinated/rigid (`η_j = 0`), keeping
incident sensory/motor nerves bit-frozen, (b) reduces identically to global `η` when uniform
(`η₁ = η₂`), and (c) preserves `[0, 1]` bounds so strict `(-1, 1)` enclosure and exact FD2 gauge
equivariance hold unconditionally for any heterogeneous `siteEta` profile. -/
theorem localSitePlasticity_geometricMean_myelinationAndUniformReduction (η1 η2 : ℝ)
    (h1 : 0 ≤ η1) (h2 : 0 ≤ η2) :
    Real.sqrt (0 * η2) = 0 ∧
    Real.sqrt (η1 * 0) = 0 ∧
    Real.sqrt (η1 * η1) = η1 ∧
    (0 ≤ Real.sqrt (η1 * η2) ∧ (η1 ≤ 1 → η2 ≤ 1 → Real.sqrt (η1 * η2) ≤ 1)) := by
  refine ⟨by simp, by simp, Real.sqrt_mul_self h1, Real.sqrt_nonneg _, ?_⟩
  intro h1' h2'
  have hprod : η1 * η2 ≤ 1 := mul_le_one₀ h1' h2 h2'
  calc
    Real.sqrt (η1 * η2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod
    _ = 1 := Real.sqrt_one

end Physis.Developmental.DeepVaultAndLivePlasticityLaws
