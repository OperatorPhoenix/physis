import Mathlib

/-!
# Canonical Organism Dynamical Species Laws (`D1–D3`)

Machine-checked, `0 sorry` formalization of the closed catalog of dynamical species permitted
under the Canonical Organism Dynamics Contract (`platform/ORGANISM_DYNAMICS_CONTRACT.md`):

1. **`activity` (Lipschitz Continuous Instantaneous Field Primitives & Threshold Exclusion):**
   - `reluVal`, `clipVal`, `positiveFloorDiv`: 1-Lipschitz continuity and boundedness.
   - `stepIndicator_not_lipschitz`: formal refutation proving that discontinuous threshold
     indicators (`select` / Heaviside step) admit **no** finite Lipschitz constant `L ≥ 0`,
     justifying their compile-time exclusion (`D1`) from continuous cortical/synaptic fields.

2. **`field_ode` (Continuous-Time Leaky Field, Working Memory & Counterfactual Streams):**
   - `leakyFieldStep dt lam x drive = (1 - dt * lam) * x + dt * drive`:
     - `leakyFieldStep_mem_Icc`: forward invariant box `[-B, B]` under `0 ≤ dt`, `0 ≤ lam`,
       `dt * lam ≤ 1`, `|drive| ≤ lam * B`.
     - `leakyFieldStep_contraction`: exact state contraction factor `1 - dt * lam`.
     - `leakyFieldStep_rate_exact`: exact continuous-time vector field `(x⁺ - x) / dt = drive - lam * x`.
     - `leakyFieldStep_half_grain_cauchy` & `leakyFieldStep_half_grain_bound`: exact two-half-grain
       vs. one-grain Euler defect `(dt^2 * lam / 4) * (lam * x - drive)`, establishing `O(dt^2)`
       local / `O(dt)` global Cauchy convergence (`D3`).
     - `leakyFieldStep_unstable_of_dt_lam_gt_two`: adversary converse proving strict norm blow-up
       when `dt * lam > 2`.

3. **`synapse_ode` (Local Decay + Modulated Outer-Product Plasticity):**
   - `hebbianDecayStep dt lam w gamma post pre = (1 - dt * lam) * w + dt * gamma * post * pre`:
     forward weight box `[-Wmax, Wmax]`, exact `dt → 0` rate limit, and zero-modulator contraction.

4. **`homeostatic_ode` (Self-Throttling Metabolic Stock, Motive Force & Comfort Potential):**
   - `motiveForce b kb = b / (b + kb)` (`∈ [0, 1)`, monotone on `[0, ∞)`).
   - `comfortPotential b bs kn = kn * (b - bs)^2 / (b + bs)` (`≥ 0`, unique zero at `b = bs`).
   - `homeostaticStockStep_nonneg`: Michaelis-Menten burn throttling preserves `0 ≤ b⁺` whenever
     `dt * cost ≤ b + kb` and `loss ≤ pay`.

5. **`integrate_and_fire`, `kernel_draw` & `count_step` (Bounded Pulse Oscillators, Simplex
   Emission Kernels & Single-Layer Capacity Recruitment):**
   - `integrateAndFireResetStep_mem_Ico` & `integrateAndFireSubStep_mem_Ico`: forward invariance of
     `[0, th)` for relaxation oscillators.
   - `simplexScoreKernel_pos_and_sum_one`: strictly positive floor-clamped quadratic emission
     probabilities summing identically to `1`.
   - `capacityCountStep_bounds`: monotone discrete unit recruitment bounded in `[0, cap]`.
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. `activity`: Lipschitz Continuous Primitives vs. Discontinuous Step Adversary -/

/-- Canonical rectified linear unit `max z 0`. -/
def reluVal (z : ℝ) : ℝ := max z 0

/-- `reluVal` is globally 1-Lipschitz across `ℝ`. -/
theorem reluVal_lipschitz (x y : ℝ) : |reluVal x - reluVal y| ≤ |x - y| := by
  unfold reluVal
  exact abs_max_sub_max_le_abs x y 0

/-- Canonical interval clamp `min (max z lo) hi`. -/
def clipVal (lo hi z : ℝ) : ℝ := min (max z lo) hi

/-- `clipVal lo hi z` lies inside `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clipVal_mem_Icc (lo hi z : ℝ) (h : lo ≤ hi) :
    lo ≤ clipVal lo hi z ∧ clipVal lo hi z ≤ hi := by
  unfold clipVal
  exact ⟨le_min (le_max_right z lo) h, min_le_right _ _⟩

/-- `clipVal lo hi` is globally 1-Lipschitz across `ℝ`. -/
theorem clipVal_lipschitz (lo hi x y : ℝ) :
    |clipVal lo hi x - clipVal lo hi y| ≤ |x - y| := by
  unfold clipVal
  have h1 : |min (max x lo) hi - min (max y lo) hi| ≤
      max |max x lo - max y lo| |(hi : ℝ) - hi| := abs_min_sub_min_le_max _ _ _ _
  have h2 : |max x lo - max y lo| ≤ |x - y| := abs_max_sub_max_le_abs x y lo
  have hmax0 : max |max x lo - max y lo| |(hi : ℝ) - hi| = |max x lo - max y lo| := by
    rw [sub_self, abs_zero]
    exact max_eq_left (abs_nonneg _)
  exact le_trans h1 (le_trans (le_of_eq hmax0) h2)

/-- Division with a strictly positive additive denominator floor `base + posTerm`. -/
noncomputable def positiveFloorDiv (num base posTerm : ℝ) : ℝ :=
  num / (base + posTerm)

/-- Positive-floor division is uniformly bounded by `M / base` whenever `0 < base`, `0 ≤ posTerm`,
and `|num| ≤ M`. -/
theorem positiveFloorDiv_bounded (num base posTerm M : ℝ)
    (hbase : 0 < base) (hpos : 0 ≤ posTerm) (hnum : |num| ≤ M) :
    |positiveFloorDiv num base posTerm| ≤ M / base := by
  unfold positiveFloorDiv
  have hM : 0 ≤ M := le_trans (abs_nonneg num) hnum
  have hden : 0 < base + posTerm := by linarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden hbase]
  nlinarith

/-- Discontinuous Heaviside threshold indicator (`select` step). -/
noncomputable def stepIndicator (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

/-- **Planted Adversary Refutation (`D1`):** The discontinuous `stepIndicator` fails to be
`L`-Lipschitz for every candidate `L ≥ 0`. -/
theorem stepIndicator_not_lipschitz (L : ℝ) (hL : 0 ≤ L) :
    ∃ x y : ℝ, L * |x - y| < |stepIndicator x - stepIndicator y| := by
  refine ⟨0, -(1 / (L + 2)), ?_⟩
  have hden : 0 < L + 2 := by linarith
  have hpos : 0 < 1 / (L + 2) := one_div_pos.mpr hden
  have hy_neg : -(1 / (L + 2)) < 0 := neg_lt_zero.mpr hpos
  have hx0 : stepIndicator 0 = 1 := by
    unfold stepIndicator
    exact if_pos (le_refl 0)
  have hy0 : stepIndicator (-(1 / (L + 2))) = 0 := by
    unfold stepIndicator
    exact if_neg (not_le.mpr hy_neg)
  rw [hx0, hy0]
  have habs : |(0 : ℝ) - -(1 / (L + 2))| = 1 / (L + 2) := by
    rw [zero_sub, neg_neg, abs_of_pos hpos]
  rw [habs, show |(1 : ℝ) - 0| = 1 by norm_num]
  rw [mul_one_div, div_lt_one hden]
  linarith

/-! ## 2. `field_ode`: Continuous-Time Leaky Field & Grain Cauchy Consistency -/

/-- Canonical explicit-Euler step of a continuous leaky field `dx/dt = drive - lam * x`. -/
def leakyFieldStep (dt lam x drive : ℝ) : ℝ :=
  (1 - dt * lam) * x + dt * drive

/-- Forward box invariance: `[-B, B]` is forward-invariant under `leakyFieldStep` whenever
`0 ≤ dt`, `0 ≤ lam`, `dt * lam ≤ 1`, and `|drive| ≤ lam * B`. -/
theorem leakyFieldStep_mem_Icc (dt lam B x drive : ℝ)
    (hdt0 : 0 ≤ dt) (hlam0 : 0 ≤ lam) (hdt1 : dt * lam ≤ 1)
    (hx : |x| ≤ B) (hdrive : |drive| ≤ lam * B) :
    |leakyFieldStep dt lam x drive| ≤ B := by
  unfold leakyFieldStep
  have _ := hlam0
  have h1 : 0 ≤ 1 - dt * lam := by linarith
  calc
    |(1 - dt * lam) * x + dt * drive|
        ≤ |(1 - dt * lam) * x| + |dt * drive| := abs_add_le _ _
    _ = (1 - dt * lam) * |x| + dt * |drive| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hdt0]
    _ ≤ (1 - dt * lam) * B + dt * (lam * B) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hx h1)
          (mul_le_mul_of_nonneg_left hdrive hdt0)
    _ = B := by ring

/-- Exact homogeneous contraction factor `1 - dt * lam` between two field states under shared drive. -/
theorem leakyFieldStep_contraction (dt lam x y drive : ℝ)
    (hdt0 : 0 ≤ dt) (hlam0 : 0 ≤ lam) (hdt1 : dt * lam ≤ 1) :
    |leakyFieldStep dt lam x drive - leakyFieldStep dt lam y drive| =
      (1 - dt * lam) * |x - y| := by
  have _ := hdt0
  have _ := hlam0
  have h1 : 0 ≤ 1 - dt * lam := by linarith
  have hdiff : leakyFieldStep dt lam x drive - leakyFieldStep dt lam y drive =
      (1 - dt * lam) * (x - y) := by
    unfold leakyFieldStep
    ring
  rw [hdiff, abs_mul, abs_of_nonneg h1]

/-- Continuous-time consistency: `(x⁺ - x) / dt` equals the exact vector field `drive - lam * x`. -/
theorem leakyFieldStep_rate_exact (dt lam x drive : ℝ) (hdt : dt ≠ 0) :
    (leakyFieldStep dt lam x drive - x) / dt = drive - lam * x := by
  unfold leakyFieldStep
  field_simp [hdt]
  ring

/-- Exact two-half-grain vs. single-grain Euler Cauchy identity (`O(dt^2)` local truncation defect). -/
theorem leakyFieldStep_half_grain_cauchy (dt lam x drive : ℝ) :
    leakyFieldStep (dt / 2) lam (leakyFieldStep (dt / 2) lam x drive) drive -
      leakyFieldStep dt lam x drive =
    (dt ^ 2 * lam / 4) * (lam * x - drive) := by
  unfold leakyFieldStep
  ring

/-- Norm envelope on single-tick grain halving (`dt` vs. `dt / 2`). -/
theorem leakyFieldStep_half_grain_bound (dt lam x drive : ℝ) :
    |leakyFieldStep (dt / 2) lam (leakyFieldStep (dt / 2) lam x drive) drive -
      leakyFieldStep dt lam x drive| ≤
    (dt ^ 2 * |lam| / 4) * |lam * x - drive| := by
  rw [leakyFieldStep_half_grain_cauchy]
  have hsq : 0 ≤ dt ^ 2 := sq_nonneg dt
  apply le_of_eq
  calc
    |dt ^ 2 * lam / 4 * (lam * x - drive)|
        = |dt ^ 2 * lam / 4| * |lam * x - drive| := abs_mul _ _
    _ = (dt ^ 2 * |lam| / 4) * |lam * x - drive| := by
        congr 1
        rw [abs_div, abs_mul, abs_of_nonneg hsq, show |(4 : ℝ)| = 4 by norm_num]

/-- **Planted Adversary Refutation (`D2` Step-Pin Guard):** When `dt * lam > 2`, zero-drive
`leakyFieldStep` strictly amplifies every nonzero state `x ≠ 0`. -/
theorem leakyFieldStep_unstable_of_dt_lam_gt_two (dt lam x : ℝ)
    (hunstable : 2 < dt * lam) (hx : x ≠ 0) :
    |x| < |leakyFieldStep dt lam x 0| := by
  unfold leakyFieldStep
  simp only [mul_zero, add_zero]
  rw [abs_mul]
  have hgt1 : 1 < |1 - dt * lam| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have hxpos : 0 < |x| := abs_pos.mpr hx
  calc
    |x| = 1 * |x| := (one_mul |x|).symm
    _ < |1 - dt * lam| * |x| := mul_lt_mul_of_pos_right hgt1 hxpos

/-! ## 3. `synapse_ode`: Local Modulated Outer-Product Plasticity with Decay -/

/-- Canonical local plasticity step `w⁺ = (1 - dt * lam) * w + dt * gamma * post * pre`. -/
def hebbianDecayStep (dt lam w gamma post pre : ℝ) : ℝ :=
  (1 - dt * lam) * w + dt * gamma * post * pre

/-- Forward synaptic box invariance: `|w| ≤ Wmax` is preserved whenever `0 ≤ dt`, `0 < lam`,
`dt * lam ≤ 1`, and `|gamma * post * pre| ≤ lam * Wmax`. -/
theorem hebbianDecayStep_mem_Icc (dt lam Wmax w gamma post pre : ℝ)
    (hdt0 : 0 ≤ dt) (hlam0 : 0 < lam) (hdt1 : dt * lam ≤ 1)
    (hw : |w| ≤ Wmax) (hdrive : |gamma * post * pre| ≤ lam * Wmax) :
    |hebbianDecayStep dt lam w gamma post pre| ≤ Wmax := by
  have heq : hebbianDecayStep dt lam w gamma post pre =
      leakyFieldStep dt lam w (gamma * post * pre) := by
    unfold hebbianDecayStep leakyFieldStep
    ring
  rw [heq]
  exact leakyFieldStep_mem_Icc dt lam Wmax w (gamma * post * pre)
    hdt0 (le_of_lt hlam0) hdt1 hw hdrive

/-- Continuous-time plasticity rate: `(w⁺ - w) / dt = gamma * post * pre - lam * w`. -/
theorem hebbianDecayStep_rate_exact (dt lam w gamma post pre : ℝ) (hdt : dt ≠ 0) :
    (hebbianDecayStep dt lam w gamma post pre - w) / dt =
      gamma * post * pre - lam * w := by
  unfold hebbianDecayStep
  field_simp [hdt]
  ring

/-- With zero neuromodulator gain `gamma = 0`, synaptic magnitude contracts monotonically. -/
theorem hebbianDecayStep_zero_modulator_contracts (dt lam w post pre : ℝ)
    (hdt0 : 0 ≤ dt) (hlam0 : 0 ≤ lam) (hdt1 : dt * lam ≤ 1) :
    |hebbianDecayStep dt lam w 0 post pre| ≤ |w| := by
  unfold hebbianDecayStep
  simp only [mul_zero, zero_mul, add_zero]
  have h1 : 0 ≤ 1 - dt * lam := by linarith
  have hle1 : 1 - dt * lam ≤ 1 := by nlinarith
  rw [abs_mul, abs_of_nonneg h1]
  calc
    (1 - dt * lam) * |w| ≤ 1 * |w| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg w)
    _ = |w| := one_mul |w|

/-! ## 4. `homeostatic_ode`: Motive Force, Comfort Potential & Self-Throttling Stock -/

/-- Michaelis-Menten motive force `Φ(b) = b / (b + kb)`. -/
noncomputable def motiveForce (b kb : ℝ) : ℝ := b / (b + kb)

/-- For `0 ≤ b` and `0 < kb`, `motiveForce b kb ∈ [0, 1)`. -/
theorem motiveForce_mem_Ico (b kb : ℝ) (hb : 0 ≤ b) (hkb : 0 < kb) :
    0 ≤ motiveForce b kb ∧ motiveForce b kb < 1 := by
  unfold motiveForce
  have hden : 0 < b + kb := by linarith
  refine ⟨div_nonneg hb (le_of_lt hden), ?_⟩
  rw [div_lt_one hden]
  linarith

/-- `motiveForce` is monotone increasing in metabolic stock `b` on `[0, ∞)`. -/
theorem motiveForce_mono (b₁ b₂ kb : ℝ) (hb₁ : 0 ≤ b₁) (hle : b₁ ≤ b₂) (hkb : 0 < kb) :
    motiveForce b₁ kb ≤ motiveForce b₂ kb := by
  unfold motiveForce
  have hd1 : 0 < b₁ + kb := by linarith
  have hd2 : 0 < b₂ + kb := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- Homeostatic comfort potential `V(b) = kn * (b - bs)^2 / (b + bs)`. -/
noncomputable def comfortPotential (b bs kn : ℝ) : ℝ :=
  kn * (b - bs) ^ 2 / (b + bs)

/-- `comfortPotential` is non-negative and vanishes if and only if stock equals setpoint `b = bs`. -/
theorem comfortPotential_nonneg_and_setpoint (b bs kn : ℝ)
    (hb : 0 ≤ b) (hbs : 0 < bs) (hkn : 0 < kn) :
    0 ≤ comfortPotential b bs kn ∧ (comfortPotential b bs kn = 0 ↔ b = bs) := by
  unfold comfortPotential
  have hden : 0 < b + bs := by linarith
  refine ⟨div_nonneg (mul_nonneg (le_of_lt hkn) (sq_nonneg _)) (le_of_lt hden), ?_⟩
  rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ((hkn0 | hbs_eq) | hden0)
    · exfalso; linarith
    · exact hbs_eq
    · exfalso; linarith
  · intro heq
    exact Or.inl (Or.inr heq)

/-- Metabolic stock step `b⁺ = b - dt * Φ(b) * cost + pay - loss`. -/
noncomputable def homeostaticStockStep (b kb dt cost pay loss : ℝ) : ℝ :=
  b - dt * motiveForce b kb * cost + pay - loss

/-- Self-throttling non-negativity: because metabolic burn scales by `Φ(b) = b / (b + kb)`,
stock `b⁺` remains non-negative whenever `dt * cost ≤ b + kb` and `loss ≤ pay`. -/
theorem homeostaticStockStep_nonneg (b kb dt cost pay loss : ℝ)
    (hb : 0 ≤ b) (hkb : 0 < kb) (hloss_pay : loss ≤ pay) (hstep : dt * cost ≤ b + kb) :
    0 ≤ homeostaticStockStep b kb dt cost pay loss := by
  unfold homeostaticStockStep motiveForce
  have hden : 0 < b + kb := by linarith
  have hburn_le : dt * (b / (b + kb)) * cost ≤ b := by
    have hrew : dt * (b / (b + kb)) * cost = b * (dt * cost) / (b + kb) := by ring
    rw [hrew, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hstep hb
  linarith

/-! ## 5. `integrate_and_fire`, `kernel_draw` & `count_step` -/

/-- Threshold crossing event `[th ≤ H + dt * rate]` of a relaxation oscillator. -/
noncomputable def integrateAndFireEvent (H dt rate th : ℝ) : ℝ :=
  if th ≤ H + dt * rate then 1 else 0

/-- Reset-to-zero relaxation oscillator step `(1 - ev) * (H + dt * rate)`. -/
noncomputable def integrateAndFireResetStep (H dt rate th : ℝ) : ℝ :=
  (1 - integrateAndFireEvent H dt rate th) * (H + dt * rate)

/-- Threshold-subtraction relaxation oscillator step `H + dt * rate - th * ev`. -/
noncomputable def integrateAndFireSubStep (H dt rate th : ℝ) : ℝ :=
  H + dt * rate - th * integrateAndFireEvent H dt rate th

/-- Forward invariance of `[0, th)` under `integrateAndFireResetStep` for all non-negative drives. -/
theorem integrateAndFireResetStep_mem_Ico (H dt rate th : ℝ)
    (hH0 : 0 ≤ H) (hH1 : H < th) (hth : 0 < th) (hdr : 0 ≤ dt * rate) :
    0 ≤ integrateAndFireResetStep H dt rate th ∧ integrateAndFireResetStep H dt rate th < th := by
  unfold integrateAndFireResetStep integrateAndFireEvent
  have _ := hH1
  by_cases hcross : th ≤ H + dt * rate
  · simp [hcross, hth]
  · have hlt : H + dt * rate < th := lt_of_not_ge hcross
    simp only [hcross, ↓reduceIte, sub_zero, one_mul]
    exact ⟨by linarith, hlt⟩

/-- Forward invariance of `[0, th)` under `integrateAndFireSubStep` whenever `0 ≤ dt * rate ≤ th`. -/
theorem integrateAndFireSubStep_mem_Ico (H dt rate th : ℝ)
    (hH0 : 0 ≤ H) (hH1 : H < th) (hdr0 : 0 ≤ dt * rate) (hdr1 : dt * rate ≤ th) :
    0 ≤ integrateAndFireSubStep H dt rate th ∧ integrateAndFireSubStep H dt rate th < th := by
  unfold integrateAndFireSubStep integrateAndFireEvent
  by_cases hcross : th ≤ H + dt * rate
  · simp only [hcross, ↓reduceIte, mul_one]
    exact ⟨by linarith, by linarith⟩
  · have hlt : H + dt * rate < th := lt_of_not_ge hcross
    simp only [hcross, ↓reduceIte, mul_zero, sub_zero]
    exact ⟨by linarith, hlt⟩

/-- Positive-floor quadratic emission kernel `max(z_i, eps)^2 / ∑_j max(z_j, eps)^2`. -/
noncomputable def simplexScoreKernel {n : ℕ} (eps : ℝ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  (max (z i) eps) ^ 2 / ∑ j : Fin n, (max (z j) eps) ^ 2

/-- Every channel of `simplexScoreKernel` is strictly positive and their sum equals `1` identically. -/
theorem simplexScoreKernel_pos_and_sum_one {n : ℕ} [NeZero n] (eps : ℝ) (heps : 0 < eps)
    (z : Fin n → ℝ) :
    (∀ i : Fin n, 0 < simplexScoreKernel eps z i) ∧
      ∑ i : Fin n, simplexScoreKernel eps z i = 1 := by
  have hterm_pos : ∀ j : Fin n, 0 < (max (z j) eps) ^ 2 := by
    intro j
    exact sq_pos_of_pos (lt_of_lt_of_le heps (le_max_right (z j) eps))
  have i0 : Fin n := ⟨0, NeZero.pos n⟩
  have hsum_pos : 0 < ∑ j : Fin n, (max (z j) eps) ^ 2 := by
    calc
      0 < (max (z i0) eps) ^ 2 := hterm_pos i0
      _ ≤ ∑ j : Fin n, (max (z j) eps) ^ 2 :=
        Finset.single_le_sum (fun j _ => le_of_lt (hterm_pos j)) (Finset.mem_univ i0)
  refine ⟨fun i => div_pos (hterm_pos i) hsum_pos, ?_⟩
  unfold simplexScoreKernel
  rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]

/-- Capacity-bounded discrete recruitment counter `n⁺ = if ev ∧ n < cap then n + 1 else n`. -/
def capacityCountStep (n cap : ℕ) (ev : Bool) : ℕ :=
  if ev ∧ n < cap then n + 1 else n

/-- `capacityCountStep` is monotonically non-decreasing and stays inside `[0, cap]`. -/
theorem capacityCountStep_bounds (n cap : ℕ) (ev : Bool) (hn : n ≤ cap) :
    n ≤ capacityCountStep n cap ev ∧ capacityCountStep n cap ev ≤ cap := by
  unfold capacityCountStep
  by_cases h : (ev = true) ∧ n < cap
  · simp only [h.1, h.2, and_self, ↓reduceIte]
    exact ⟨Nat.le_succ n, Nat.succ_le_of_lt h.2⟩
  · simp only [h, ↓reduceIte]
    exact ⟨le_refl n, hn⟩

end Physis.Developmental
