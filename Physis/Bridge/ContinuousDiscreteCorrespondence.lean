import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant
import Arche.Core
import Arche.Phase.CTS01_05_PhaseAndQuorum
import Arche.Phase.CTS06_09_DeadzoneAndMinsky

/-!
# PHYSIS Continuous–Discrete Correspondence & Sharp Obstructions (`Track C1`)

Machine-checked (`0 sorry`, `0` warnings, `[Classical.choice, Quot.sound, propext]` only) formal
characterization of the exact mathematical relationship between the two `PHYSIS` dynamical
substrates:

- **Continuous Developmental Physics (`D1–D6`, `SpeciesLaws`, `ScaleFreeAndTransplant`):**
  Real-valued explicit-Euler leaky fields `leakyFieldStep`, signed `weberNorm`, Michaelis–Menten
  `motiveForce`, octave-spaced `geometricDecayRate`, and exact `S_K` permutation equivariance.
- **Discrete Positive-Cone Embodied Dynamics (`OL1–OL2`, `TopologicalOrganismRev3Laws`, `CTS_01`–`CTS_06`):**
  Positive-cone saturating multilinear hypergraph updates with quiet-rest deadzone `shrinkTau`,
  relaxation rate `r ∈ (0, 1]`, integer edge multiplicities `m ∈ {0, ..., M_max}`, and synchronous
  updates.

## Main Results (8 Flagship Theorems)

1. **`C1_exact_positive_cone_leaky_weber_conjugacy`** (`C1.1–C1.2`): Exact algebraic conjugacy at
   `τ = 0, r = Δt · λ` on `x ≥ 0` between `leakyFieldStep` driven by `λ · weberNorm` (specializing
   to `motiveForce` at `bar_s = 0`) and the unshrunk positive-cone hypergraph update, together with
   `S_K` channel equivariance and multi-timescale octave Euler stability preservation.
2. **`C1_dual_rail_signed_weber_cocontraction_identity`** (`C1.2`): Cross-shunted dual positive-cone
   rails `(x⁺, x⁻) ∈ [0, ∞)²` satisfy the exact Renshaw co-contraction identity
   `F⁺ - F⁻ = (x⁺ - x⁻) / (ε + bar_s + |x⁺ - x⁻| + 2 · min(x⁺, x⁻))`, realizing signed `weberNorm`
   iff `x⁺ = x⁻ ∨ min(x⁺, x⁻) = 0` and strictly damping gain under co-contraction (`min > 0`).
3. **`C1_contractive_deadzone_all_time_uniform_error_bound`** (`C1.3`): For any `L`-Lipschitz
   operator with `0 ≤ L < 1`, deadzone perturbation stays uniformly bounded for ALL `t : ℕ` by
   `(1 - r(1 - L))^t |x₀ - z₀| + τ / (1 - L)`.
4. **`C1_lipschitz_finite_horizon_gronwall_deadzone_bound`** (`C1.3`): For general `L > 1`, exact
   finite-horizon discrete Grönwall bound paired with `leakyFieldStep_half_grain_bound`.
5. **`C1_obstruction_deadzone_noninvertible_vs_euler_positivity`** (`C1.5` Obstruction 1): Strict
   finite-time positivity & injectivity of Euler decay (`0 < Δt · λ < 1`) vs. 1-tick non-invertible
   deadzone collapse of `(0, τ]` under `r = 1, τ > 0` (crediting `CTS_06` for fractional `0 < r < 1`).
6. **`C1_obstruction_saddle_node_gap_infinite_horizon_divergence`** (`C1.5` Obstruction 2): For
   EVERY `m_s > 0` and EVERY `τ ∈ (0, 1)`, there exists a load `c ∈ (c*(m_s, τ), m_s / 4)` with
   `O(1)` (`≥ 1/2`) finite-time divergence between `τ = 0` persistence and `τ > 0` collapse (built
   directly atop `cts01a` and `cts01b`).
7. **`C1_obstruction_native_integer_multiplicity_quantization_gap`** (`C1.5` Obstruction 3): Against
   any bounded integer multiplicity alphabet `m ∈ {0, ..., M_max}` (`M_max ≥ 1`), the midpoint weight
   `1/2` has uniform strictly positive response gap `≥ g z g_L / (2 (g_L + g M_max z)²)` from every
   native 1-edge integer-multiplicity realization.
8. **`C1_obstruction_single_rail_zerosum_and_async_gauss_seidel_asymmetry`** (`C1.5` Obstructions 4–5):
   (a) single-rail nonnegative zero-sum competition vanishes identically (`z = 0`), (b) stiff CFL
   `Δt · λ ∈ (1, 2)` flips polarity while positive-cone rates `r ∈ (0, 1]` stay nonnegative, and
   (c) sequential Gauss–Seidel evaluation on a symmetric 2-node mutual shunt breaks `S₂` symmetry
   strictly whenever `0 < g ≤ g_L` and `z₀ > 0`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Physis.Bridge.ContinuousDiscreteCorrespondence

open Real
open Physis.Developmental
open Arche.Core
open Arche.Phase.CTS01_05_PhaseAndQuorum
open Arche.Phase.CTS06_09_DeadzoneAndMinsky

/-! ## §1. Exact Positive-Cone Leaky–Weber Conjugacy & Dual-Rail Co-Contraction (`C1.1–C1.2`) -/

/-- Positive-cone leaky saturating step with deadzone `tau` and relaxation rate `r = dt * lam`. -/
noncomputable def posConeWeberStep (dt lam eps bar_s tau x : ℝ) : ℝ :=
  (1 - dt * lam) * x + dt * lam * shrinkTau tau (x / (eps + bar_s + x))

/-- **Row 1 (`C1_exact_positive_cone_leaky_weber_conjugacy`):**
On the nonnegative orthant `x ≥ 0` with `τ = 0` and `r = dt * lam`, the positive-cone saturating
hypergraph step agrees identically with `leakyFieldStep dt lam x (lam * weberNorm eps bar_s x)`
(specializing to `motiveForce x eps` at `bar_s = 0`), commutes identically with all `S_K` channel
permutations, and preserves multi-timescale octave Euler stability across all `k : ℕ`. -/
theorem C1_exact_positive_cone_leaky_weber_conjugacy {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (dt lam eps bar_s tau x : ℝ) (xv : Fin n → ℝ) (k : ℕ)
    (heps : 0 < eps) (hs : 0 ≤ bar_s) (hx : 0 ≤ x)
    (hdt : 0 < dt) (hlam : 0 < lam) (hstab : dt * lam ≤ 1) :
    posConeWeberStep dt lam eps bar_s 0 x =
      leakyFieldStep dt lam x (lam * weberNorm eps bar_s x) ∧
    weberNorm eps 0 x = motiveForce x eps ∧
    (fun i => posConeWeberStep dt lam eps bar_s tau (permVec σ xv i)) =
      permVec σ (fun i => posConeWeberStep dt lam eps bar_s tau (xv i)) ∧
    (0 < dt * geometricDecayRate lam k ∧ dt * geometricDecayRate lam k ≤ 1) := by
  have hden_pos : 0 < eps + bar_s + x := by linarith
  have hfrac_nn : 0 ≤ x / (eps + bar_s + x) := div_nonneg hx hden_pos.le
  have hsh0 : shrinkTau 0 (x / (eps + bar_s + x)) = x / (eps + bar_s + x) := by
    unfold shrinkTau
    split_ifs with h1 h2
    · ring
    · linarith
    · have hle : x / (eps + bar_s + x) ≤ 0 := not_lt.1 h1
      linarith
  have hconj : posConeWeberStep dt lam eps bar_s 0 x =
      leakyFieldStep dt lam x (lam * weberNorm eps bar_s x) := by
    unfold posConeWeberStep leakyFieldStep weberNorm
    rw [hsh0, abs_of_nonneg hx]
    ring
  have hmot : weberNorm eps 0 x = motiveForce x eps := by
    unfold weberNorm motiveForce
    rw [abs_of_nonneg hx]
    congr 1
    ring
  have hequiv :
      (fun i => posConeWeberStep dt lam eps bar_s tau (permVec σ xv i)) =
        permVec σ (fun i => posConeWeberStep dt lam eps bar_s tau (xv i)) := by
    ext i
    rfl
  obtain ⟨hgk_pos, hgk_le⟩ := geometricDecayRate_euler_stable dt lam k hdt hlam hstab
  exact ⟨hconj, hmot, hequiv, ⟨mul_pos hdt hgk_pos, hgk_le⟩⟩

/-- **Planted Single-Rail Negative-Input Obstruction:** On `x < 0`, signed `weberNorm` is strictly
negative whereas a single-rail nonnegative projection yields `0`, refuting single-rail realization. -/
theorem C1_single_rail_negative_input_obstruction (eps bar_s x : ℝ)
    (heps : 0 < eps) (hs : 0 ≤ bar_s) (hx : x < 0) :
    weberNorm eps bar_s x < 0 ∧
      shrinkTau 0 (max 0 x / (eps + bar_s + max 0 x)) = 0 := by
  have hden : 0 < eps + bar_s + |x| := by positivity
  have hneg : weberNorm eps bar_s x < 0 := by
    unfold weberNorm
    exact div_neg_of_neg_of_pos hx hden
  have hmax : max 0 x = 0 := max_eq_left hx.le
  have hsh : shrinkTau 0 (max 0 x / (eps + bar_s + max 0 x)) = 0 := by
    rw [hmax, zero_div]
    unfold shrinkTau
    simp
  exact ⟨hneg, hsh⟩

/-- Positive rail of a cross-shunted dual-rail Weber realization. -/
noncomputable def dualRailPos (eps bar_s xp xm : ℝ) : ℝ :=
  xp / (eps + bar_s + xp + xm)

/-- Negative rail of a cross-shunted dual-rail Weber realization. -/
noncomputable def dualRailNeg (eps bar_s xp xm : ℝ) : ℝ :=
  xm / (eps + bar_s + xp + xm)

private lemma add_eq_abs_sub_add_two_min (xp xm : ℝ) :
    xp + xm = |xp - xm| + 2 * min xp xm := by
  rcases le_total xp xm with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- **Row 2 (`C1_dual_rail_signed_weber_cocontraction_identity`):**
Cross-shunted dual positive-cone rails `(x⁺, x⁻) ∈ [0, ∞)²` satisfy the exact Renshaw co-contraction
identity, realize signed `weberNorm eps bar_s (x⁺ - x⁻)` if and only if `x⁺ = x⁻` or `min(x⁺, x⁻) = 0`,
and strictly damp output magnitude whenever `x⁺ ≠ x⁻` and `min(x⁺, x⁻) > 0`. -/
theorem C1_dual_rail_signed_weber_cocontraction_identity (eps bar_s xp xm : ℝ)
    (heps : 0 < eps) (hs : 0 ≤ bar_s) (hxp : 0 ≤ xp) (hxm : 0 ≤ xm) :
    dualRailPos eps bar_s xp xm - dualRailNeg eps bar_s xp xm =
      (xp - xm) / (eps + bar_s + |xp - xm| + 2 * min xp xm) ∧
    (dualRailPos eps bar_s xp xm - dualRailNeg eps bar_s xp xm = weberNorm eps bar_s (xp - xm) ↔
      (xp = xm ∨ min xp xm = 0)) ∧
    (xp ≠ xm → 0 < min xp xm →
      |dualRailPos eps bar_s xp xm - dualRailNeg eps bar_s xp xm| <
        |weberNorm eps bar_s (xp - xm)|) := by
  have hden_eq : eps + bar_s + xp + xm = eps + bar_s + |xp - xm| + 2 * min xp xm := by
    have hsum := add_eq_abs_sub_add_two_min xp xm
    linarith
  have hid : dualRailPos eps bar_s xp xm - dualRailNeg eps bar_s xp xm =
      (xp - xm) / (eps + bar_s + |xp - xm| + 2 * min xp xm) := by
    unfold dualRailPos dualRailNeg
    rw [← sub_div, hden_eq]
  have hmin_nn : 0 ≤ min xp xm := le_min hxp hxm
  have hden_w : 0 < eps + bar_s + |xp - xm| := by positivity
  have hden_d : 0 < eps + bar_s + |xp - xm| + 2 * min xp xm := by linarith
  have hiff :
      dualRailPos eps bar_s xp xm - dualRailNeg eps bar_s xp xm = weberNorm eps bar_s (xp - xm) ↔
        (xp = xm ∨ min xp xm = 0) := by
    rw [hid]
    unfold weberNorm
    rw [div_eq_div_iff hden_d.ne' hden_w.ne']
    constructor
    · intro heq
      have hprod : (xp - xm) * (2 * min xp xm) = 0 := by linarith
      rcases mul_eq_zero.1 hprod with hsub | h2m
      · exact Or.inl (sub_eq_zero.1 hsub)
      · exact Or.inr (by linarith)
    · rintro (rfl | hm0)
      · ring
      · rw [hm0]; ring
  have hdamp : xp ≠ xm → 0 < min xp xm →
      |dualRailPos eps bar_s xp xm - dualRailNeg eps bar_s xp xm| <
        |weberNorm eps bar_s (xp - xm)| := by
    intro hne hmin_pos
    rw [hid]
    unfold weberNorm
    rw [abs_div, abs_div, abs_of_pos hden_d, abs_of_pos hden_w]
    have hnum_pos : 0 < |xp - xm| := abs_pos.2 (sub_ne_zero.2 hne)
    rw [div_lt_div_iff₀ hden_d hden_w]
    nlinarith
  exact ⟨hid, hiff, hdamp⟩

/-! ## §2. Uniform Contractive & Finite-Horizon Grönwall Error Bounds (`C1.3`) -/

/-- Exact Lipschitz deviation of `shrinkTau tau` from the identity: `|shrinkTau tau y - y| ≤ tau`. -/
lemma abs_shrinkTau_sub_le (tau y : ℝ) (htau : 0 ≤ tau) :
    |shrinkTau tau y - y| ≤ tau := by
  unfold shrinkTau
  split_ifs with h1 h2
  · have : y - tau - y = -tau := by ring
    rw [this, abs_neg, abs_of_nonneg htau]
  · have : y + tau - y = tau := by ring
    rw [this, abs_of_nonneg htau]
  · rw [zero_sub, abs_neg]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Unshrunk (`τ = 0`) leaky iterator `x_{t+1} = (1 - r) x_t + r F(x_t)`. -/
noncomputable def contLeakyIter (F : ℝ → ℝ) (r x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => (1 - r) * contLeakyIter F r x0 t + r * F (contLeakyIter F r x0 t)

/-- Shrunk (`τ ≥ 0`) leaky iterator `z_{t+1} = (1 - r) z_t + r shrinkTau τ (F(z_t))`. -/
noncomputable def discLeakyIter (F : ℝ → ℝ) (r tau z0 : ℝ) : ℕ → ℝ
  | 0 => z0
  | t + 1 => (1 - r) * discLeakyIter F r tau z0 t + r * shrinkTau tau (F (discLeakyIter F r tau z0 t))

private lemma leaky_step_error_bound (F : ℝ → ℝ) (L r tau x z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (htau : 0 ≤ tau)
    (hLip : ∀ a b, |F a - F b| ≤ L * |a - b|) :
    |((1 - r) * x + r * F x) - ((1 - r) * z + r * shrinkTau tau (F z))| ≤
      (1 - r + r * L) * |x - z| + r * tau := by
  have h1mr : 0 ≤ 1 - r := by linarith
  have hdecomp :
      ((1 - r) * x + r * F x) - ((1 - r) * z + r * shrinkTau tau (F z)) =
        (1 - r) * (x - z) + r * (F x - F z) + r * (F z - shrinkTau tau (F z)) := by ring
  rw [hdecomp]
  have htri1 :
      |(1 - r) * (x - z) + r * (F x - F z) + r * (F z - shrinkTau tau (F z))| ≤
        |(1 - r) * (x - z) + r * (F x - F z)| + |r * (F z - shrinkTau tau (F z))| :=
    abs_add_le _ _
  have htri2 :
      |(1 - r) * (x - z) + r * (F x - F z)| ≤
        |(1 - r) * (x - z)| + |r * (F x - F z)| :=
    abs_add_le _ _
  have hterm1 : |(1 - r) * (x - z)| = (1 - r) * |x - z| := by
    rw [abs_mul, abs_of_nonneg h1mr]
  have hterm2 : |r * (F x - F z)| ≤ r * (L * |x - z|) := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left (hLip x z) hr0
  have hterm3 : |r * (F z - shrinkTau tau (F z))| ≤ r * tau := by
    rw [abs_mul, abs_of_nonneg hr0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_shrinkTau_sub_le tau (F z) htau) hr0
  linarith

/-- **Row 3 (`C1_contractive_deadzone_all_time_uniform_error_bound`):**
For any `L`-Lipschitz operator `F` with `0 ≤ L < 1`, relaxation rate `r ∈ (0, 1]`, and deadzone
`τ ≥ 0`, the continuous-vs-discrete trajectory error stays uniformly bounded for ALL `t : ℕ` by
`(1 - r(1 - L))^t |x₀ - z₀| + τ / (1 - L)`. -/
theorem C1_contractive_deadzone_all_time_uniform_error_bound (F : ℝ → ℝ) (L r tau x0 z0 : ℝ)
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (htau : 0 ≤ tau)
    (hLip : ∀ a b, |F a - F b| ≤ L * |a - b|) :
    ∀ t : ℕ,
      |contLeakyIter F r x0 t - discLeakyIter F r tau z0 t| ≤
        (1 - r * (1 - L)) ^ t * |x0 - z0| + tau / (1 - L) := by
  set q : ℝ := 1 - r * (1 - L)
  have h1mL : 0 < 1 - L := by linarith
  have hq_nn : 0 ≤ q := by
    dsimp [q]
    nlinarith
  intro t
  induction t with
  | zero =>
    dsimp [contLeakyIter, discLeakyIter]
    have hdiv_nn : 0 ≤ tau / (1 - L) := div_nonneg htau h1mL.le
    simp only [pow_zero, one_mul]
    linarith
  | succ t ih =>
    dsimp [contLeakyIter, discLeakyIter]
    have hstep := leaky_step_error_bound F L r tau
      (contLeakyIter F r x0 t) (discLeakyIter F r tau z0 t) hr0.le hr1 htau hLip
    have hq_eq : 1 - r + r * L = q := by dsimp [q]; ring
    rw [hq_eq] at hstep
    have hmul : q * |contLeakyIter F r x0 t - discLeakyIter F r tau z0 t| ≤
        q * (q ^ t * |x0 - z0| + tau / (1 - L)) :=
      mul_le_mul_of_nonneg_left ih hq_nn
    have halg : q * (q ^ t * |x0 - z0| + tau / (1 - L)) + r * tau =
        q ^ (t + 1) * |x0 - z0| + tau / (1 - L) := by
      rw [pow_succ']
      have hqt : q * (tau / (1 - L)) + r * tau = tau / (1 - L) := by
        dsimp [q]
        field_simp [h1mL.ne']
        ring
      linarith
    linarith

/-- **Row 4 (`C1_lipschitz_finite_horizon_gronwall_deadzone_bound`):**
For general `L > 1` (e.g., bistable quadratic latches), exact finite-horizon discrete Grönwall
divergence envelope `(1 + r(L - 1))^t |x₀ - z₀| + τ ((1 + r(L - 1))^t - 1) / (L - 1)`, paired
with the single-step Euler half-grain discrepancy bound (`leakyFieldStep_half_grain_bound`). -/
theorem C1_lipschitz_finite_horizon_gronwall_deadzone_bound (F : ℝ → ℝ) (L r tau x0 z0 : ℝ)
    (dt lam x_e drive : ℝ)
    (hL : 1 < L) (hr0 : 0 < r) (hr1 : r ≤ 1) (htau : 0 ≤ tau)
    (hLip : ∀ a b, |F a - F b| ≤ L * |a - b|) :
    (∀ t : ℕ,
      |contLeakyIter F r x0 t - discLeakyIter F r tau z0 t| ≤
        (1 + r * (L - 1)) ^ t * |x0 - z0| +
          tau * (((1 + r * (L - 1)) ^ t - 1) / (L - 1))) ∧
    |leakyFieldStep (dt / 2) lam (leakyFieldStep (dt / 2) lam x_e drive) drive -
      leakyFieldStep dt lam x_e drive| ≤
        (dt ^ 2 * |lam| / 4) * |lam * x_e - drive| := by
  refine ⟨?_, leakyFieldStep_half_grain_bound dt lam x_e drive⟩
  set a : ℝ := 1 + r * (L - 1)
  have hLm1 : 0 < L - 1 := by linarith
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  intro t
  induction t with
  | zero =>
    dsimp [contLeakyIter, discLeakyIter]
    simp
  | succ t ih =>
    dsimp [contLeakyIter, discLeakyIter]
    have hstep := leaky_step_error_bound F L r tau
      (contLeakyIter F r x0 t) (discLeakyIter F r tau z0 t) hr0.le hr1 htau hLip
    have ha_eq : 1 - r + r * L = a := by dsimp [a]; ring
    rw [ha_eq] at hstep
    have hmul : a * |contLeakyIter F r x0 t - discLeakyIter F r tau z0 t| ≤
        a * (a ^ t * |x0 - z0| + tau * ((a ^ t - 1) / (L - 1))) :=
      mul_le_mul_of_nonneg_left ih ha_pos.le
    have halg : a * (a ^ t * |x0 - z0| + tau * ((a ^ t - 1) / (L - 1))) + r * tau =
        a ^ (t + 1) * |x0 - z0| + tau * ((a ^ (t + 1) - 1) / (L - 1)) := by
      rw [pow_succ']
      have htail : a * (tau * ((a ^ t - 1) / (L - 1))) + r * tau =
          tau * ((a * a ^ t - 1) / (L - 1)) := by
        dsimp [a]
        field_simp [hLm1.ne']
        ring
      linarith
    linarith

/-! ## §3. Five Sharp Continuous–Discrete Obstructions (`C1.5`) -/

private lemma euler_zero_drive_iter (dt lam x : ℝ) (n : ℕ) :
    ((fun y => leakyFieldStep dt lam y 0)^[n]) x = (1 - dt * lam) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold leakyFieldStep
    rw [pow_succ']
    ring

/-- **Row 5 (`C1_obstruction_deadzone_noninvertible_vs_euler_positivity` — Obstruction 1):**
Under `0 < dt * lam < 1`, zero-drive explicit-Euler decay keeps every positive initial state
strictly positive and strictly order-preserving (injective) for ALL finite steps `n : ℕ`, whereas
`r = 1, τ > 0` deadzone `shrinkTau` collapses EVERY pair `0 < x₁ < x₂ ≤ τ` non-invertibly to `0`
in a single tick (complementing `cts06_fractional_rate_positive_floor_and_finite_time_geometric_tail`). -/
theorem C1_obstruction_deadzone_noninvertible_vs_euler_positivity
    (dt lam tau x1 x2 : ℝ)
    (hdtlam0 : 0 < dt * lam) (hdtlam1 : dt * lam < 1)
    (hx1 : 0 < x1) (hx12 : x1 < x2) (hx2 : x2 ≤ tau) :
    (∀ n : ℕ,
      0 < ((fun y => leakyFieldStep dt lam y 0)^[n]) x1 ∧
      ((fun y => leakyFieldStep dt lam y 0)^[n]) x1 <
        ((fun y => leakyFieldStep dt lam y 0)^[n]) x2) ∧
    leakyFieldStep dt lam x1 0 < x1 ∧
    (shrinkTau tau x1 = 0 ∧ shrinkTau tau x2 = 0) := by
  have h1m : 0 < 1 - dt * lam := by linarith
  refine ⟨fun n => ?_, ?_, ?_, ?_⟩
  · rw [euler_zero_drive_iter, euler_zero_drive_iter]
    have hp : 0 < (1 - dt * lam) ^ n := pow_pos h1m n
    exact ⟨mul_pos hp hx1, mul_lt_mul_of_pos_left hx12 hp⟩
  · unfold leakyFieldStep
    have hdec : 0 < (dt * lam) * x1 := mul_pos hdtlam0 hx1
    linarith
  · unfold shrinkTau
    rw [if_neg (not_lt.2 (hx12.le.trans hx2)), if_neg (by linarith)]
  · unfold shrinkTau
    rw [if_neg (not_lt.2 hx2), if_neg (by linarith)]

/-- **Row 6 (`C1_obstruction_saddle_node_gap_infinite_horizon_divergence` — Obstruction 2):**
Directly applying `cts01a` and `cts01b`: for EVERY `m_s > 0` and EVERY positive deadzone `τ ∈ (0, 1)`,
there exists a load `c ∈ (c*(m_s, τ), m_s / 4)` such that from `z₀ = 1/2`, the `τ = 0` trajectory
persists at `≥ 1/2` for ALL `t : ℕ` while the `τ > 0, r = 1` trajectory collapses to exact `0` at
some finite tick `T`, producing an `O(1)` (`≥ 1/2`) divergence no matter how small `τ > 0` is. -/
theorem C1_obstruction_saddle_node_gap_infinite_horizon_divergence
    (m_s tau : ℝ) (hms : 0 < m_s) (htau0 : 0 < tau) (htau1 : tau < 1) :
    ∃ c : ℝ,
      cStar m_s tau < c ∧ c < m_s / 4 ∧
      (∀ t : ℕ, (1 / 2 : ℝ) ≤ ((latchLeakyStep m_s c 0 1)^[t]) (1 / 2)) ∧
      (∃ T : ℕ,
        ((latchLeakyStep m_s c tau 1)^[T]) (1 / 2) = 0 ∧
        (1 / 2 : ℝ) ≤
          |((latchLeakyStep m_s c 0 1)^[T]) (1 / 2) -
            ((latchLeakyStep m_s c tau 1)^[T]) (1 / 2)|) := by
  have h1 := cts01a_positive_tau_multirate_saddle_node_phase_diagram
    m_s 1 tau 1 hms zero_lt_one htau0.le htau1 zero_lt_one le_rfl
  obtain ⟨hs_pos, hs_ub, hz0_half, hc0_quarter, hcs_lt⟩ := h1.1
  have hcs_lt_q : cStar m_s tau < m_s / 4 := hcs_lt htau0
  have hcs_pos : 0 < cStar m_s tau := by
    unfold cStar cCurve
    have hnum : 0 < m_s * (zStar tau ^ 2 * (1 - tau - zStar tau)) := by
      have h1mt : 0 < 1 - tau - zStar tau := by linarith
      positivity
    have hden : 0 < zStar tau + tau := by linarith
    exact div_pos hnum hden
  let c : ℝ := (cStar m_s tau + m_s / 4) / 2
  have hc_gt : cStar m_s tau < c := by dsimp [c]; linarith
  have hc_lt : c < m_s / 4 := by dsimp [c]; linarith
  have hc_pos : 0 < c := hcs_pos.trans hc_gt
  have h0 := cts01a_positive_tau_multirate_saddle_node_phase_diagram
    m_s c 0 1 hms hc_pos le_rfl zero_lt_one zero_lt_one le_rfl
  have hpersist : ∀ t : ℕ, (1 / 2 : ℝ) ≤ ((latchLeakyStep m_s c 0 1)^[t]) (1 / 2) := by
    intro t
    have hcle0 : c ≤ cStar m_s 0 := by rw [hc0_quarter]; exact hc_lt.le
    have hsurv := h0.2.2.1 hcle0 (1 / 2) (by rw [hz0_half]) (by norm_num) t
    rw [hz0_half] at hsurv
    exact hsurv.1
  obtain ⟨T, hT_zero⟩ := cts01b_positive_tau_subcritical_finite_time_zero_extinction
    m_s c tau (1 / 2) hms hc_pos htau0 htau1 hc_gt (by norm_num) (by norm_num)
  refine ⟨c, hc_gt, hc_lt, hpersist, ⟨T, hT_zero, ?_⟩⟩
  rw [hT_zero, sub_zero]
  have hge := hpersist T
  have hnn : 0 ≤ ((latchLeakyStep m_s c 0 1)^[T]) (1 / 2) := by linarith
  rw [abs_of_nonneg hnn]
  exact hge

/-- Single-edge saturating positive-cone response `g * w * z / (gL + g * w * z)`. -/
noncomputable def monomialResponse (g gL w z : ℝ) : ℝ :=
  (g * w * z) / (gL + g * w * z)

/-- **Row 7 (`C1_obstruction_native_integer_multiplicity_quantization_gap` — Obstruction 3):**
Against any bounded integer multiplicity alphabet `m ∈ {0, ..., M_max}` (`M_max ≥ 1`), the midpoint
continuous weight `w = 1/2` maintains a strictly positive uniform response gap
`≥ g z g_L / (2 (g_L + g M_max z)²)` from EVERY native integer-multiplicity realization. -/
theorem C1_obstruction_native_integer_multiplicity_quantization_gap
    (g gL z : ℝ) (M_max : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hz : 0 < z) (hM : 1 ≤ M_max) :
    0 < g * z * gL / (2 * (gL + g * (M_max : ℝ) * z) ^ 2) ∧
    ∀ m : ℕ, m ≤ M_max →
      g * z * gL / (2 * (gL + g * (M_max : ℝ) * z) ^ 2) ≤
        |monomialResponse g gL (1 / 2) z - monomialResponse g gL (m : ℝ) z| := by
  have hM_ge1 : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM
  have hdenM_pos : 0 < gL + g * (M_max : ℝ) * z := by positivity
  have hgap_pos : 0 < g * z * gL / (2 * (gL + g * (M_max : ℝ) * z) ^ 2) := by positivity
  refine ⟨hgap_pos, fun m hm => ?_⟩
  have hm_le : (m : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hm
  have hden_half : 0 < gL + g * (1 / 2 : ℝ) * z := by positivity
  have hden_m : 0 < gL + g * (m : ℝ) * z := by positivity
  have hhalf_le_M : gL + g * (1 / 2 : ℝ) * z ≤ gL + g * (M_max : ℝ) * z := by
    have hgz : 0 < g * z := mul_pos hg hz
    have : (1 / 2 : ℝ) * (g * z) ≤ (M_max : ℝ) * (g * z) :=
      mul_le_mul_of_nonneg_right (by linarith) hgz.le
    linarith
  have hm_le_M : gL + g * (m : ℝ) * z ≤ gL + g * (M_max : ℝ) * z := by
    have hgz : 0 < g * z := mul_pos hg hz
    have : (m : ℝ) * (g * z) ≤ (M_max : ℝ) * (g * z) :=
      mul_le_mul_of_nonneg_right hm_le hgz.le
    linarith
  have hprod_le :
      (gL + g * (1 / 2 : ℝ) * z) * (gL + g * (m : ℝ) * z) ≤
        (gL + g * (M_max : ℝ) * z) ^ 2 := by
    rw [sq]
    exact mul_le_mul hhalf_le_M hm_le_M hden_m.le hdenM_pos.le
  have hdiff :
      monomialResponse g gL (1 / 2) z - monomialResponse g gL (m : ℝ) z =
        (g * z * gL * ((1 / 2 : ℝ) - (m : ℝ))) /
          ((gL + g * (1 / 2 : ℝ) * z) * (gL + g * (m : ℝ) * z)) := by
    unfold monomialResponse
    field_simp [hden_half.ne', hden_m.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hden_half hden_m)]
  have hhalf_gap : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - (m : ℝ)| := by
    cases m with
    | zero => norm_num
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hnum_ge : (1 / 2 : ℝ) * (g * z * gL) ≤ |g * z * gL * ((1 / 2 : ℝ) - (m : ℝ))| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hmul : (1 / 2 : ℝ) * (g * z * gL) ≤ |(1 / 2 : ℝ) - (m : ℝ)| * (g * z * gL) :=
      mul_le_mul_of_nonneg_right hhalf_gap (by positivity)
    linarith
  have hden2_pos : 0 < 2 * (gL + g * (M_max : ℝ) * z) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden2_pos (mul_pos hden_half hden_m)]
  have h1 : g * z * gL * ((gL + g * (1 / 2 : ℝ) * z) * (gL + g * (m : ℝ) * z)) ≤
      g * z * gL * (gL + g * (M_max : ℝ) * z) ^ 2 :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have h2 : g * z * gL * (gL + g * (M_max : ℝ) * z) ^ 2 ≤
      |g * z * gL * ((1 / 2 : ℝ) - (m : ℝ))| * (2 * (gL + g * (M_max : ℝ) * z) ^ 2) := by
    nlinarith
  exact h1.trans h2

/-- Symmetric 2-node mutual shunt target `g * a / (gL + g * a + g * b)`. -/
noncomputable def mutualShuntTarget (g gL a b : ℝ) : ℝ :=
  (g * a) / (gL + g * a + g * b)

/-- **Row 8 (`C1_obstruction_single_rail_zerosum_and_async_gauss_seidel_asymmetry` — Obstructions 4–5):**
1. **Single-rail zero-sum / negative-valence impossibility:** Any nonnegative vector `z ∈ [0, ∞)^n`
   with `∑_i z_i = 0` vanishes identically (`∀ i, z i = 0`).
2. **Stiff Euler CFL sign-flip vs. positive-cone nonnegativity:** When `1 < dt * lam < 2` and `0 < x₀`,
   zero-drive `leakyFieldStep dt lam x₀ 0 < 0` flips polarity, whereas any convex relaxation
   `r ∈ (0, 1]` toward a nonnegative target stays `≥ 0`.
3. **Synchronous Jacobi vs. sequential Gauss–Seidel `S₂` symmetry breaking:** On a symmetric 2-node
   mutual shunt with `0 < g ≤ g_L` and `z₀ > 0`, synchronous evaluation yields equal outputs
   `y_sync = f(z₀, z₀)`, whereas updating node 2 sequentially after node 1 strictly increases node 2
   (`f(z₀, z₀) < f(z₀, f(z₀, z₀))`), breaking `S₂` channel symmetry in one sweep. -/
theorem C1_obstruction_single_rail_zerosum_and_async_gauss_seidel_asymmetry
    {n : ℕ} (z : Fin n → ℝ)
    (dt lam x0 r target g gL z0 : ℝ)
    (hz_nn : ∀ i : Fin n, 0 ≤ z i) (hz_sum : ∑ i : Fin n, z i = 0)
    (hcfl_gt1 : 1 < dt * lam) (hcfl_lt2 : dt * lam < 2) (hx0 : 0 < x0)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htarget : 0 ≤ target)
    (hg : 0 < g) (hgL : 0 < gL) (hg_le : g ≤ gL) (hz0 : 0 < z0) :
    (∀ i : Fin n, z i = 0) ∧
    ((-x0 < leakyFieldStep dt lam x0 0 ∧ leakyFieldStep dt lam x0 0 < 0) ∧
      0 ≤ (1 - r) * x0 + r * target) ∧
    mutualShuntTarget g gL z0 z0 <
      mutualShuntTarget g gL z0 (mutualShuntTarget g gL z0 z0) := by
  have hzero : ∀ i : Fin n, z i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hz_nn j)).1 hz_sum i (Finset.mem_univ i)
  have hflip_gt : -x0 < leakyFieldStep dt lam x0 0 := by
    unfold leakyFieldStep
    nlinarith
  have hflip : leakyFieldStep dt lam x0 0 < 0 := by
    unfold leakyFieldStep
    nlinarith
  have hpos_cone : 0 ≤ (1 - r) * x0 + r * target := by
    have h1mr : 0 ≤ 1 - r := by linarith
    nlinarith
  set y : ℝ := mutualShuntTarget g gL z0 z0
  have hden_sync : 0 < gL + g * z0 + g * z0 := by positivity
  have hy_lt_z0 : y < z0 := by
    change (g * z0) / (gL + g * z0 + g * z0) < z0
    rw [div_lt_iff₀ hden_sync]
    have h1 : g * z0 ≤ gL * z0 := mul_le_mul_of_nonneg_right hg_le hz0.le
    have h2 : 0 < g * z0 * z0 := mul_pos (mul_pos hg hz0) hz0
    linarith
  have hy_pos : 0 < y := by
    change 0 < (g * z0) / (gL + g * z0 + g * z0)
    exact div_pos (mul_pos hg hz0) hden_sync
  have hden_gs : 0 < gL + g * z0 + g * y := by positivity
  have hgs_gt : y < mutualShuntTarget g gL z0 y := by
    change (g * z0) / (gL + g * z0 + g * z0) < (g * z0) / (gL + g * z0 + g * y)
    rw [div_lt_div_iff₀ hden_sync hden_gs]
    have hgz : 0 < g * z0 := mul_pos hg hz0
    have hden_lt : gL + g * z0 + g * y < gL + g * z0 + g * z0 := by
      have : g * y < g * z0 := mul_lt_mul_of_pos_left hy_lt_z0 hg
      linarith
    exact mul_lt_mul_of_pos_left hden_lt hgz
  exact ⟨hzero, ⟨⟨hflip_gt, hflip⟩, hpos_cone⟩, hgs_gt⟩

end Physis.Bridge.ContinuousDiscreteCorrespondence
