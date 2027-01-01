import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil

/-!
# Scale-Free Normalization, Multi-Timescale Memory, Forward Re-Afference & Core-Adapter Firewall (`D6`)

Machine-checked, `0 sorry` formalization of the scale-free internal physics and Core-Adapter
decoupling laws (`platform/ORGANISM_DYNAMICS_CONTRACT.md` Clause `D6`):

1. **Gain-Spoofing Adversary & Lipschitz Gain Cap (`Gap 1` Closure):**
   - `scaledClip_arbitrarily_steep`: proves that without a gain cap, `clipVal 0 1 (G * x)` realizes
     arbitrarily steep threshold slopes `> M` for any `M ≥ 0`.
   - `boundedGainLinear_lipschitz`: bounding gain magnitude `|g| ≤ Gmax` caps linear slope by `Gmax`.

2. **Rational Naka-Rushton / Weber-Fechner Gain Normalization (`weberNorm`):**
   - `weberNorm eps bar_s x = x / (eps + bar_s + |x|)`:
     - `weberNorm_abs_lt_one`: strictly bounded inside `(-1, 1)` for **every** `x : ℝ` whenever
       `0 < eps` and `0 ≤ bar_s` (preventing interval-box overflow even on sudden `1000×` external
       amplitude shocks before `bar_s` adapts).
     - `weberNorm_odd`: exact sign-symmetry `weberNorm eps bar_s (-x) = -weberNorm eps bar_s x`.
     - `weberNorm_scale_invariant`: exact homogeneity invariance under joint rescaling `(c*eps, c*bar_s, c*x)`.
     - `weberNorm_asymptotic_scale_free`: at fixed `eps > 0`, rescaling `(bar_s, x) ↦ (c*bar_s, c*x)`
       approaches exact scale-free `x / (bar_s + |x|)` at rate `≤ eps / (c * (bar_s + |x|))`.
     - `weberNorm_lipschitz`: globally `1 / (eps + bar_s)`-Lipschitz across all `x, y : ℝ`.

3. **Geometric Multi-Timescale Memory Spectrum (`geometricDecayRate`):**
   - `geometricDecayRate lam0 k = lam0 / 2^k`: strictly positive, strictly decreasing across octave
     index `k`, and automatically Euler-stable (`dt * (lam0 / 2^k) ≤ 1`) whenever `dt * lam0 ≤ 1`.

4. **Zero-Reward Forward Re-Afference Kaczmarz Contraction (`forwardRow_kaczmarz_contraction`):**
   - Exact Pythagorean identity proving that updating a forward predictor row by prediction error
     `(x_obs - ⟨w, φ⟩) φ` strictly contracts squared parameter error `‖w⁺ - w*‖₂² < ‖w - w*‖₂²`
     whenever `0 < eta < 2 / ‖φ‖₂²` and prediction error is nonzero — grounding sensors and actuators
     during zero-reward autonomous exploration.

5. **Core-Adapter Decoupled Equivariance (`adapter_core_decoupled_equivariance`):**
   - Permuting raw external sensor wires `σS ∈ S_{n_sens}` and raw actuator wires `σM ∈ S_{K_raw}`
     conjugates only the peripheral `AdapterSpec` matrices `(W_enc, W_dec)` while leaving the
     `MindSpec` latent bus `x_lat : Fin d_lat → ℝ` and latent intention `a_lat : Fin d_act → ℝ`
     **identically invariant (`id`)**, and permuting latent counterfactual slots `σB ∈ S_B` leaves
     aggregated latent action proposals strictly invariant (`counterfactualSlot_perm_invariant`).
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Gain-Spoofing Adversary & Bounded-Gain Lipschitz Control -/

/-- **Planted Adversary Refutation (`D1` Gain Spoof):** Without a gain cap, `clipVal 0 1 (G * x)`
achieves difference quotient strictly exceeding any `M ≥ 0` across `[0, 1 / (M + 1)]`. -/
theorem scaledClip_arbitrarily_steep (M : ℝ) (hM : 0 ≤ M) :
    ∃ (G x y : ℝ), x ≠ y ∧
      M * |x - y| < |clipVal 0 1 (G * x) - clipVal 0 1 (G * y)| := by
  let G : ℝ := M + 1
  have hG : 0 < G := by dsimp [G]; linarith
  refine ⟨G, 1 / G, 0, ne_of_gt (one_div_pos.mpr hG), ?_⟩
  have hx1 : G * (1 / G) = 1 := mul_one_div_cancel (ne_of_gt hG)
  have hy0 : G * 0 = 0 := mul_zero G
  rw [hx1, hy0]
  have hc1 : clipVal 0 1 1 = 1 := by unfold clipVal; norm_num
  have hc0 : clipVal 0 1 0 = 0 := by unfold clipVal; norm_num
  rw [hc1, hc0, sub_zero, abs_of_pos (one_div_pos.mpr hG), show |(1 : ℝ) - 0| = 1 by norm_num]
  rw [mul_one_div, div_lt_one hG]
  dsimp [G]
  linarith

/-- Bounding scalar gain magnitude `|g| ≤ Gmax` caps linear Lipschitz amplification by `Gmax`. -/
theorem boundedGainLinear_lipschitz (g Gmax x y : ℝ) (hg : |g| ≤ Gmax) :
    |g * x - g * y| ≤ Gmax * |x - y| := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)

/-! ## 2. Rational Naka-Rushton / Weber-Fechner Gain Normalization (`weberNorm`) -/

/-- Canonical rational Naka-Rushton / Weber-Fechner divisive gain normalizer
`x / (eps + bar_s + |x|)`. -/
noncomputable def weberNorm (eps bar_s x : ℝ) : ℝ :=
  x / (eps + bar_s + |x|)

/-- Unconditional unit-interval enclosure: for every `x : ℝ`, `|weberNorm eps bar_s x| < 1`
whenever `0 < eps` and `0 ≤ bar_s`. -/
theorem weberNorm_abs_lt_one (eps bar_s x : ℝ) (heps : 0 < eps) (hs : 0 ≤ bar_s) :
    |weberNorm eps bar_s x| < 1 := by
  unfold weberNorm
  have hden : 0 < eps + bar_s + |x| := by positivity
  rw [abs_div, abs_of_pos hden, div_lt_one hden]
  linarith

/-- Odd sign symmetry of `weberNorm`. -/
theorem weberNorm_odd (eps bar_s x : ℝ) :
    weberNorm eps bar_s (-x) = -weberNorm eps bar_s x := by
  unfold weberNorm
  rw [abs_neg, neg_div]

/-- Exact joint scale invariance under `(eps, bar_s, x) ↦ (c * eps, c * bar_s, c * x)` (`0 < c`). -/
theorem weberNorm_scale_invariant (c eps bar_s x : ℝ) (hc : 0 < c) :
    weberNorm (c * eps) (c * bar_s) (c * x) = weberNorm eps bar_s x := by
  unfold weberNorm
  rw [abs_mul, abs_of_pos hc]
  have hden : c * eps + c * bar_s + c * |x| = c * (eps + bar_s + |x|) := by ring
  rw [hden, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Asymptotic scale invariance at fixed `eps > 0`: rescaling `(bar_s, x) ↦ (c * bar_s, c * x)`
stays within `eps / (c * (bar_s + |x|))` of the exact scale-free ratio `x / (bar_s + |x|)`. -/
theorem weberNorm_asymptotic_scale_free (c eps bar_s x : ℝ)
    (hc : 0 < c) (heps : 0 < eps) (hs : 0 ≤ bar_s) (hx : x ≠ 0) :
    |weberNorm eps (c * bar_s) (c * x) - x / (bar_s + |x|)| ≤
      eps / (c * (bar_s + |x|)) := by
  unfold weberNorm
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hbx : 0 < bar_s + |x| := by linarith
  have hcbx : 0 < c * (bar_s + |x|) := mul_pos hc hbx
  rw [abs_mul, abs_of_pos hc]
  have hden1 : 0 < eps + c * bar_s + c * |x| := by linarith
  have hdiff :
      c * x / (eps + c * bar_s + c * |x|) - x / (bar_s + |x|) =
        (-eps * x) / ((eps + c * bar_s + c * |x|) * (bar_s + |x|)) := by
    field_simp [ne_of_gt hden1, ne_of_gt hbx]
    ring
  rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_pos heps,
    abs_of_pos (mul_pos hden1 hbx), div_le_div_iff₀ (mul_pos hden1 hbx) hcbx]
  have h1 : eps * |x| ≤ eps * (bar_s + |x|) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt heps)
  have h2 : c * (bar_s + |x|) ≤ eps + c * bar_s + c * |x| := by linarith
  calc
    eps * |x| * (c * (bar_s + |x|))
        ≤ (eps * (bar_s + |x|)) * (eps + c * bar_s + c * |x|) :=
          mul_le_mul h1 h2 (le_of_lt hcbx) (mul_nonneg (le_of_lt heps) (le_of_lt hbx))
    _ = eps * ((eps + c * bar_s + c * |x|) * (bar_s + |x|)) := by ring

private lemma weberNorm_lipschitz_nonneg_nonpos (a x y : ℝ)
    (ha : 0 < a) (hx : 0 ≤ x) (hy : y ≤ 0) :
    |x / (a + |x|) - y / (a + |y|)| ≤ (1 / a) * |x - y| := by
  have hdx : 0 < a + x := by linarith
  have hdy : 0 < a - y := by linarith
  rw [abs_of_nonneg hx, abs_of_nonpos hy, show a + -y = a - y by ring]
  rw [abs_of_nonneg (show 0 ≤ x - y by linarith)]
  have hfrac : x / (a + x) - y / (a - y) = (a * (x - y) - 2 * x * y) / ((a + x) * (a - y)) := by
    field_simp [ne_of_gt hdx, ne_of_gt hdy]
    ring
  have hnum_nonneg : 0 ≤ a * (x - y) - 2 * x * y := by nlinarith
  rw [hfrac, abs_div, abs_of_nonneg hnum_nonneg, abs_of_pos (mul_pos hdx hdy), one_div_mul_eq_div,
    div_le_div_iff₀ (mul_pos hdx hdy) ha]
  nlinarith [sq_nonneg (x + y)]

/-- `weberNorm eps bar_s` is globally `(1 / (eps + bar_s))`-Lipschitz across `ℝ`. -/
theorem weberNorm_lipschitz (eps bar_s x y : ℝ) (heps : 0 < eps) (hs : 0 ≤ bar_s) :
    |weberNorm eps bar_s x - weberNorm eps bar_s y| ≤ (1 / (eps + bar_s)) * |x - y| := by
  unfold weberNorm
  set a : ℝ := eps + bar_s
  have ha : 0 < a := by dsimp [a]; linarith
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · -- 0 ≤ x, 0 ≤ y
    have hdx : 0 < a + x := by linarith
    have hdy : 0 < a + y := by linarith
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    have hfrac : x / (a + x) - y / (a + y) = a * (x - y) / ((a + x) * (a + y)) := by
      field_simp [ne_of_gt hdx, ne_of_gt hdy]
      ring
    rw [hfrac, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos hdx hdy), one_div_mul_eq_div,
      div_le_div_iff₀ (mul_pos hdx hdy) ha]
    have ha2 : a * a ≤ (a + x) * (a + y) := by nlinarith
    calc
      a * |x - y| * a = |x - y| * (a * a) := by ring
      _ ≤ |x - y| * ((a + x) * (a + y)) := mul_le_mul_of_nonneg_left ha2 (abs_nonneg _)
  · -- 0 ≤ x, y ≤ 0
    exact weberNorm_lipschitz_nonneg_nonpos a x y ha hx hy
  · -- x ≤ 0, 0 ≤ y (symmetric to previous case)
    rw [abs_sub_comm, abs_sub_comm x y]
    exact weberNorm_lipschitz_nonneg_nonpos a y x ha hy hx
  · -- x ≤ 0, y ≤ 0
    have hdx : 0 < a - x := by linarith
    have hdy : 0 < a - y := by linarith
    rw [abs_of_nonpos hx, abs_of_nonpos hy, show a + -x = a - x by ring, show a + -y = a - y by ring]
    have hfrac : x / (a - x) - y / (a - y) = a * (x - y) / ((a - x) * (a - y)) := by
      field_simp [ne_of_gt hdx, ne_of_gt hdy]
      ring
    rw [hfrac, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos hdx hdy), one_div_mul_eq_div,
      div_le_div_iff₀ (mul_pos hdx hdy) ha]
    have ha2 : a * a ≤ (a - x) * (a - y) := by nlinarith
    calc
      a * |x - y| * a = |x - y| * (a * a) := by ring
      _ ≤ |x - y| * ((a - x) * (a - y)) := mul_le_mul_of_nonneg_left ha2 (abs_nonneg _)

/-! ## 3. Geometric Multi-Timescale Memory Spectrum (`geometricDecayRate`) -/

/-- Octave-spaced multi-timescale decay rate `lam0 / 2^k`. -/
noncomputable def geometricDecayRate (lam0 : ℝ) (k : ℕ) : ℝ :=
  lam0 / (2 : ℝ) ^ k

/-- Every octave `k` inherits strict positivity and explicit-Euler step stability from `lam0`. -/
theorem geometricDecayRate_euler_stable (dt lam0 : ℝ) (k : ℕ)
    (hdt : 0 < dt) (hlam : 0 < lam0) (hstab : dt * lam0 ≤ 1) :
    0 < geometricDecayRate lam0 k ∧ dt * geometricDecayRate lam0 k ≤ 1 := by
  unfold geometricDecayRate
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by linarith
  refine ⟨div_pos hlam hpow_pos, ?_⟩
  have hle : lam0 / (2 : ℝ) ^ k ≤ lam0 := div_le_self (le_of_lt hlam) hpow1
  calc
    dt * (lam0 / (2 : ℝ) ^ k) ≤ dt * lam0 := mul_le_mul_of_nonneg_left hle (le_of_lt hdt)
    _ ≤ 1 := hstab

/-- Octave decay rates strictly decrease (`λ_{k+1} < λ_k`), ordering memory horizons monotonically. -/
theorem geometricDecayRate_strict_decreasing (lam0 : ℝ) (k : ℕ) (hlam : 0 < lam0) :
    geometricDecayRate lam0 (k + 1) < geometricDecayRate lam0 k := by
  unfold geometricDecayRate
  have hpk : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hpk1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
  rw [div_lt_div_iff₀ hpk1 hpk, pow_succ]
  nlinarith

/-! ## 4. Zero-Reward Forward Re-Afference Kaczmarz Contraction -/

/-- Exact Pythagorean error identity for a single-row forward predictor delta update
`w⁺_j = w_j + eta * (⟨w*, φ⟩ - ⟨w, φ⟩) * φ_j`. -/
theorem forwardRow_kaczmarz_contraction {m : ℕ}
    (w w_star phi : Fin m → ℝ) (eta : ℝ) :
    ∑ j : Fin m,
      ((w j + eta * ((∑ k : Fin m, w_star k * phi k) - (∑ k : Fin m, w k * phi k)) * phi j) -
        w_star j) ^ 2 =
      (∑ j : Fin m, (w j - w_star j) ^ 2) -
        eta * (2 - eta * ∑ j : Fin m, (phi j) ^ 2) *
          (∑ k : Fin m, (w k - w_star k) * phi k) ^ 2 := by
  set err : ℝ := ∑ k : Fin m, (w k - w_star k) * phi k
  have herr_neg : (∑ k : Fin m, w_star k * phi k) - (∑ k : Fin m, w k * phi k) = -err := by
    dsimp [err]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [herr_neg]
  have hpt : ∀ j : Fin m,
      ((w j + eta * (-err) * phi j) - w_star j) ^ 2 =
        (w j - w_star j) ^ 2 - (2 * eta * err) * ((w j - w_star j) * phi j) +
          (eta ^ 2 * err ^ 2) * (phi j) ^ 2 := by
    intro j
    ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change (∑ x : Fin m, (w x - w_star x) ^ 2) - 2 * eta * err * err +
      eta ^ 2 * err ^ 2 * ∑ i : Fin m, phi i ^ 2 =
    (∑ j : Fin m, (w j - w_star j) ^ 2) -
      eta * (2 - eta * ∑ j : Fin m, phi j ^ 2) * err ^ 2
  ring

/-- Strict squared-error contraction whenever `0 < eta`, `eta * ‖φ‖₂² < 2`, and the forward
prediction error `∑_k (w_k - w*_k) φ_k` is nonzero. -/
theorem forwardRow_strict_contraction {m : ℕ}
    (w w_star phi : Fin m → ℝ) (eta : ℝ)
    (heta0 : 0 < eta) (heta2 : eta * (∑ j : Fin m, (phi j) ^ 2) < 2)
    (herr : ∑ k : Fin m, (w k - w_star k) * phi k ≠ 0) :
    ∑ j : Fin m,
      ((w j + eta * ((∑ k : Fin m, w_star k * phi k) - (∑ k : Fin m, w k * phi k)) * phi j) -
        w_star j) ^ 2 <
      ∑ j : Fin m, (w j - w_star j) ^ 2 := by
  rw [forwardRow_kaczmarz_contraction]
  have hpos : 0 < eta * (2 - eta * ∑ j : Fin m, (phi j) ^ 2) *
      (∑ k : Fin m, (w k - w_star k) * phi k) ^ 2 := by
    have h1 : 0 < 2 - eta * ∑ j : Fin m, (phi j) ^ 2 := by linarith
    have h2 : 0 < (∑ k : Fin m, (w k - w_star k) * phi k) ^ 2 := sq_pos_of_ne_zero herr
    exact mul_pos (mul_pos heta0 h1) h2
  linarith

/-! ## 5. Core-Adapter Decoupled Equivariance (`D6`) -/

/-- **Core-Adapter Firewall Theorem (`D6`):** Permuting external sensor channels by `σS ∈ S_{n_sens}`
and external actuator channels by `σM ∈ S_{K_raw}` while conjugating only the peripheral encoder
`W_enc` and decoder `W_dec` leaves the Core Mind latent bus `Fin d_lat → ℝ` **identically invariant**
and maps `a_lat : Fin d_act → ℝ` equivariantly to `permVec σM y_raw`. -/
theorem adapter_core_decoupled_equivariance {d_lat n_sens K_raw d_act : ℕ}
    (σS : Equiv.Perm (Fin n_sens)) (σM : Equiv.Perm (Fin K_raw))
    (W_enc : Fin d_lat → Fin n_sens → ℝ) (W_dec : Fin K_raw → Fin d_act → ℝ)
    (v : Fin n_sens → ℝ) (a : Fin d_act → ℝ) :
    (fun i : Fin d_lat =>
      ∑ s : Fin n_sens, permMat (Equiv.refl _) σS W_enc i s * permVec σS v s) =
      (fun i : Fin d_lat => ∑ s : Fin n_sens, W_enc i s * v s) ∧
    (fun m : Fin K_raw =>
      ∑ q : Fin d_act, permMat σM (Equiv.refl _) W_dec m q * a q) =
      permVec σM (fun r : Fin K_raw => ∑ q : Fin d_act, W_dec r q * a q) := by
  constructor
  · exact permMat_matvec_equivariant (Equiv.refl (Fin d_lat)) σS W_enc v
  · exact permMat_matvec_equivariant σM (Equiv.refl (Fin d_act)) W_dec a

/-- Permuting latent counterfactual thought slots `σB ∈ S_B` leaves the score-weighted latent
action aggregation `∑_{b=1}^B score(C_b) P_{b, q}` strictly invariant across all `d_act` coordinates
(decoupling parallel thought count `B` from physical motor wire count `K_raw`). -/
theorem counterfactualSlot_perm_invariant {B d_lat d_act : ℕ}
    (σB : Equiv.Perm (Fin B))
    (C_slot : Fin B → Fin d_lat → ℝ) (P_act : Fin B → Fin d_act → ℝ)
    (score : (Fin d_lat → ℝ) → ℝ) :
    (fun q : Fin d_act =>
      ∑ b : Fin B, score (C_slot (σB.symm b)) * P_act (σB.symm b) q) =
    (fun q : Fin d_act =>
      ∑ b : Fin B, score (C_slot b) * P_act b q) := by
  funext q
  exact Fintype.sum_equiv σB.symm
    (fun b => score (C_slot (σB.symm b)) * P_act (σB.symm b) q)
    (fun b => score (C_slot b) * P_act b q)
    (fun _ => rfl)

end Physis.Developmental
