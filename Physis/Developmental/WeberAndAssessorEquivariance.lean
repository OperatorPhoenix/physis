import Mathlib
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant

/-!
# Channelwise Weber & Byrnes Residual-Assessor S_K Equivariance (`WeberAndAssessorEquivariance`)

Clean `0 sorry`, standard-axioms-only formalization providing exact `S_K` channelwise
equivariance for `weberNorm` and `byrnesResidualAssessor` plus strict `(-1, 1)` confinement
for `byrnesResidualAssessor`.
-/

set_option autoImplicit false

namespace Physis.Developmental

/-- Channelwise Naka-Rushton Weber normalization commutes identically with any channel permutation. -/
theorem permVec_weberNorm_equivariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (eps bar_s : ℝ) (x : Fin n → ℝ) :
    (fun i => weberNorm eps bar_s (permVec σ x i)) =
      permVec σ (fun i => weberNorm eps bar_s (x i)) := by
  ext i
  rfl

/-- Positive-cone Byrnes residual-assessor channel operator. -/
noncomputable def byrnesResidualAssessor (eps deficit prop pred : ℝ) : ℝ :=
  (prop * (1 + pred)) / (eps + deficit + |prop * (1 + pred)| + 1 / 2)

/-- Strict `(-1, 1)` confinement of `byrnesResidualAssessor` for `eps > 0` and `deficit >= 0`. -/
theorem byrnesResidualAssessor_abs_lt_one (eps deficit prop pred : ℝ)
    (heps : 0 < eps) (hd : 0 ≤ deficit) :
    |byrnesResidualAssessor eps deficit prop pred| < 1 := by
  unfold byrnesResidualAssessor
  have ha : 0 ≤ |prop * (1 + pred)| := abs_nonneg _
  have hden_pos : 0 < eps + deficit + |prop * (1 + pred)| + 1 / 2 := by linarith
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  linarith

/-- Channelwise `byrnesResidualAssessor` commutes identically with any `S_K` permutation. -/
theorem permVec_byrnesResidualAssessor_equivariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (eps deficit : ℝ) (prop pred : Fin n → ℝ) :
    (fun i => byrnesResidualAssessor eps deficit (permVec σ prop i) (permVec σ pred i)) =
      permVec σ (fun i => byrnesResidualAssessor eps deficit (prop i) (pred i)) := by
  ext i
  rfl

end Physis.Developmental
