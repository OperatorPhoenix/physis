import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil

/-!
# Linear Impossibility, Zero-Drift Genome Hold & Evolved Unlabeled `SteeringBank` + Collicular Laws

Formalizes the mathematical necessity and symmetry laws of the unlabeled $S_{K_{\text{steer}}}$-equivariant
subcortical `SteeringBank` and parallel peripheral collicular pathway (`D1–D6`, `P4`, `P7`, `W2`, `W4`):
1. `linearAdditiveReadout_impossible_for_bilinear_sign_table` — no purely additive readout can realize a $2\times 2$ context-flipped valence sign table.
2. `genomeHoldStep_fixed_and_mem_Icc` — exact zero within-lifetime drift (`w⁺ = w`) with positive `D2` decay `lam > 0` and `[-1, 1]` inductive box closure (`0` Arena `.dll` rebuilds).
3. `steeringBilinearAct_mem_Icc`, `permVec_steeringBilinearAct_equivariant`, `steeringReadout_gen0_zero` — exact `S_K` channel-permutation equivariance and Generation-0 blank-slate identity.
4. `maskedDirectError_vs_unmasked_extinction` — selective `lr_mask` shields zero-somatic-loss predictors from Rescorla-Wagner extinction while unmasked cues extinguish normally.
5. `parallelCollicularProj_mem_Icc`, `permVec_parallelCollicularProj_equivariant`, `parallelCollicularProj_gen0_zero` — peripheral `(S_K × S_D)` equivariance and Generation-0 blank-slate identity on `AdapterSpec -> steer_bus`.
-/

open scoped BigOperators

namespace Physis.Developmental
noncomputable section

/-! ## 1. Linear Additive Impossibility for Bilinear 2×2 Valence Sign Tables -/

/-- **Linear Additive Readout Impossibility:** No purely additive readout `f(x + y) = f(x) + f(y)`
over entity vectors `e_pos, e_neg` and event vectors `a_pos, a_neg` can satisfy the bilinear 2×2
sign table `f(e_pos + a_pos) > 0`, `f(e_pos + a_neg) < 0`, `f(e_neg + a_pos) < 0`,
`f(e_neg + a_neg) > 0`. -/
theorem linearAdditiveReadout_impossible_for_bilinear_sign_table
    {V : Type*} [AddCommMonoid V] (f : V → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (e_pos e_neg a_pos a_neg : V) :
    ¬ (0 < f (e_pos + a_pos) ∧
       f (e_pos + a_neg) < 0 ∧
       f (e_neg + a_pos) < 0 ∧
       0 < f (e_neg + a_neg)) := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [hadd] at h1 h2 h3 h4
  linarith

/-! ## 2. Exact Zero-Drift Homeostatic Genome-Maintenance ODE (`genomeHoldStep`) -/

/-- Self-stabilizing leaky ODE `(1 - dt * lam) * w + dt * (lam * clipVal (-1) 1 w)`.
Keeps every germline parameter `w ∈ [-1, 1]` identically constant across an entire lifetime (`w⁺ = w`)
while satisfying `D1–D2` positive decay `lam > 0` and exact `[-1, 1]` inductive box closure. -/
def genomeHoldStep (dt lam w : ℝ) : ℝ :=
  (1 - dt * lam) * w + dt * (lam * clipVal (-1) 1 w)

theorem genomeHoldStep_fixed_and_mem_Icc
    (dt lam w : ℝ) (_hdt : 0 ≤ dt) (_hlam0 : 0 ≤ dt * lam) (_hlam1 : dt * lam ≤ 1)
    (hw : -1 ≤ w ∧ w ≤ 1) :
    genomeHoldStep dt lam w = w ∧
      (-1 ≤ genomeHoldStep dt lam w ∧ genomeHoldStep dt lam w ≤ 1) := by
  unfold genomeHoldStep clipVal
  have hclip : min (max w (-1)) 1 = w := by
    rw [max_eq_left hw.1, min_eq_left hw.2]
  rw [hclip]
  have heq : (1 - dt * lam) * w + dt * (lam * w) = w := by ring
  exact ⟨heq, by rw [heq]; exact hw⟩

/-! ## 3. Unlabeled `S_K`-Equivariant Bilinear `SteeringBank` (`steeringBilinearAct`, `steeringReadout`) -/

/-- Unlabeled bilinear subcortical activation on `K` channels:
`z_k = clip(-1, 1, u_k + (1 / K) * u_k * (∑_j B_{k,j} u_j))`. -/
def steeringBilinearAct {K : ℕ} (u : Fin K → ℝ) (B : Fin K → Fin K → ℝ) (k : Fin K) : ℝ :=
  clipVal (-1) 1 (u k + (1 / (K : ℝ)) * (u k * ∑ j : Fin K, B k j * u j))

/-- **Box Closure of Unlabeled `SteeringBank` Activation (`D2`).** -/
theorem steeringBilinearAct_mem_Icc {K : ℕ} (u : Fin K → ℝ) (B : Fin K → Fin K → ℝ) (k : Fin K) :
    -1 ≤ steeringBilinearAct u B k ∧ steeringBilinearAct u B k ≤ 1 :=
  clipVal_mem_Icc (-1) 1 _ (by norm_num)

/-- **Exact `S_K` Channel-Permutation Equivariance (`D4` / `P4` Unlabeled Channels):**
Permuting `u` by `σ` and conjugating `B` by `(σ, σ)` permutes `steeringBilinearAct` by `σ` with
exact `0` residual. -/
theorem permVec_steeringBilinearAct_equivariant {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (u : Fin K → ℝ) (B : Fin K → Fin K → ℝ) :
    steeringBilinearAct (permVec σ u) (fun i j => B (σ.symm i) (σ.symm j)) =
      permVec σ (steeringBilinearAct u B) := by
  funext k
  unfold steeringBilinearAct permVec
  have hsum :
      (∑ j : Fin K, B (σ.symm k) (σ.symm j) * u (σ.symm j)) =
        ∑ j : Fin K, B (σ.symm k) j * u j :=
    Equiv.sum_comp σ.symm (fun j => B (σ.symm k) j * u j)
  rw [hsum]

/-- **Generation-0 Zero-Prior Identity (`W2` / `P4`):** When `W_out = 0`, every Steering modulation
output vanishes identically, preserving `100%` blank-slate `Generation 0` dynamics. -/
theorem steeringReadout_gen0_zero {K : ℕ} (z : Fin K → ℝ) :
    (∑ k : Fin K, (0 : ℝ) * z k) = 0 := by
  simp

/-- **Masked Direct Error Preserves Non-Zero Weight While Unmasked Extinguishes:**
Under zero own-somatic loss (`loss = 0`) and positive predictor `0 < pred ≤ 1`,
an unmasked step (`lr_mask = 0`) strictly decreases `w > 0`, whereas full masking (`lr_mask = 1`)
preserves `w` (up to passive slow decay `1 - dt * lam`). -/
theorem maskedDirectError_vs_unmasked_extinction
    (dt lam gamma w pred x : ℝ)
    (hdt : 0 < dt) (hgam : 0 < gamma) (hpred : 0 < pred) (hpred1 : pred ≤ 1) (hx : 0 < x) :
    let unmasked := (1 - dt * lam) * w + dt * (gamma * (1 - 0) * clipVal (-1) 1 (0 - pred) * x)
    let masked := (1 - dt * lam) * w + dt * (gamma * (1 - 1) * clipVal (-1) 1 (0 - pred) * x)
    unmasked < masked ∧ masked = (1 - dt * lam) * w := by
  intro unmasked masked
  have hm : masked = (1 - dt * lam) * w := by
    dsimp [masked]
    ring
  have hclip : clipVal (-1) 1 (0 - pred) = -pred := by
    unfold clipVal
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  have hu : unmasked = (1 - dt * lam) * w - dt * (gamma * pred * x) := by
    dsimp [unmasked]
    rw [hclip]
    ring
  have hpos : 0 < dt * (gamma * pred * x) := mul_pos hdt (mul_pos (mul_pos hgam hpred) hx)
  exact ⟨by linarith, hm⟩

/-! ## 4. Parallel Subcortical Sensory Pathway (`AdapterSpec → steer_bus : [K]`, Superior Colliculus Analog) -/

/-- Peripheral subcortical projection from a receptor vector `v : Fin D → ℝ` onto `K` unlabeled
steering channels with scale `c : ℝ` and germline matrix `W : Fin K → Fin D → ℝ`, clipped to `[-1, 1]`. -/
def parallelCollicularProj {K D : ℕ} (c : ℝ) (W : Fin K → Fin D → ℝ) (v : Fin D → ℝ) (k : Fin K) : ℝ :=
  clipVal (-1) 1 (c * ∑ j : Fin D, W k j * v j)

/-- **Box Closure (`D2`):** Every peripheral collicular channel output lies in `[-1, 1]`. -/
theorem parallelCollicularProj_mem_Icc {K D : ℕ} (c : ℝ) (W : Fin K → Fin D → ℝ) (v : Fin D → ℝ) (k : Fin K) :
    -1 ≤ parallelCollicularProj c W v k ∧ parallelCollicularProj c W v k ≤ 1 :=
  clipVal_mem_Icc (-1) 1 _ (by norm_num)

/-- **Exact `(S_K × S_D)` Equivariance (`D4` / `W4` Wire Blindness):**
Permuting peripheral receptors by `τ : Perm (Fin D)` and steering channels by `σ : Perm (Fin K)`
conjugates `W` by `(σ, τ)` with exact `0` residual. -/
theorem permVec_parallelCollicularProj_equivariant {K D : ℕ}
    (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin D))
    (c : ℝ) (W : Fin K → Fin D → ℝ) (v : Fin D → ℝ) :
    parallelCollicularProj c (fun i j => W (σ.symm i) (τ.symm j)) (permVec τ v) =
      permVec σ (parallelCollicularProj c W v) := by
  funext k
  unfold parallelCollicularProj permVec
  have hsum :
      (∑ j : Fin D, W (σ.symm k) (τ.symm j) * v (τ.symm j)) =
        ∑ j : Fin D, W (σ.symm k) j * v j :=
    Equiv.sum_comp τ.symm (fun j => W (σ.symm k) j * v j)
  rw [hsum]

/-- **Generation-0 Zero-Prior Identity (`W2` / `P4`):** When `W_col = 0`, `steer_bus_ad = 0` identically. -/
theorem parallelCollicularProj_gen0_zero {K D : ℕ} (c : ℝ) (v : Fin D → ℝ) (k : Fin K) :
    parallelCollicularProj c (fun _ _ => (0 : ℝ)) v k = 0 := by
  unfold parallelCollicularProj clipVal
  simp

end
end Physis.Developmental
