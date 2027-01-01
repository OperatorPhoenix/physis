import Mathlib
import Physis.Developmental.SpeciesLaws

/-!
# Port Blindness, Permutation Equivariance & Isotropic Retinotopic Stencils (`D4`)

Machine-checked, `0 sorry` formalization of the birth-symmetry and port-blindness invariants
required by Clause `D4` of `platform/ORGANISM_DYNAMICS_CONTRACT.md`:

1. **Channel / Motor / Token / Unit Permutation Equivariance (`S_M × S_A × S_k`):**
   - `permVec` & `permMat`: natural permutation group actions on vector channels and weight matrices.
   - `permVec_leakyFieldStep_equivariant`: uniform continuous field updates commute identically
     (`0` residual) with arbitrary channel permutations.
   - `permMat_hebbianDecayStep_equivariant`: outer-product modulated synaptic updates commute
     identically with paired `(σ_post, σ_pre)` channel permutations, proving exact trajectory
     equivariance from zero/isotropic birth weights.
   - `permMat_matvec_equivariant`: conjugated linear readouts commute identically with channel
     permutations (via `Fintype.sum_equiv`).
   - `permVec_simplexScoreKernel_equivariant`: emission kernel probabilities commute identically
     with motor/token channel permutations.
   - `permVec_familySum_invariant`: family aggregation across disconnected recruited pool units is
     strictly invariant under unit-index permutation `σ ∈ S_k`.
   - `asymmetricBias_refutes_perm_equivariance`: **planted adversary theorem** proving that any
     distinct birth bias `b0 ≠ b1` on two channels strictly breaks permutation equivariance.

2. **`D_4`-Isotropic 2D Local Receptor Stencil vs. Hardcoded Directional Shift Adversary:**
   - `d4IsotropicStencil α u`: 5-point local receptor coupling
     `(1 - 4 α) u_{i,j} + α (u_{i+1,j} + u_{i-1,j} + u_{i,j+1} + u_{i,j-1})` on `ZMod n × ZMod n`.
   - `d4IsotropicStencil_flipH_equivariant`, `d4IsotropicStencil_flipV_equivariant`,
     `d4IsotropicStencil_transpose_equivariant`: exact commutation with horizontal reflection,
     vertical reflection, and transpose (generating the dihedral group `D_4`).
   - `d4IsotropicStencil_mem_Icc`: convex interval preservation `[lo, hi]` for `0 ≤ α ≤ 1 / 4`.
   - `d4IsotropicStencil_mass_conserved`: exact receptor mass conservation `∑_{i,j} (S u)_{i,j} = ∑_{i,j} u_{i,j}`.
   - `directedNorthShift_refutes_flipH_equivariance`: **planted adversary theorem** proving that a
     birth-hardcoded directional shift `u_{i+1,j}` strictly violates `D_4` reflection equivariance.
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. `S_M × S_A × S_k` Channel & Recruited-Unit Permutation Equivariance -/

/-- Natural left permutation action `(σ • v)_i = v_{σ⁻¹(i)}` on `Fin n → ℝ`. -/
def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => v (σ.symm i)

/-- Paired row/column permutation action `(σp, σq) • W` on `Fin m → Fin n → ℝ`. -/
def permMat {m n : ℕ} (σp : Equiv.Perm (Fin m)) (σq : Equiv.Perm (Fin n))
    (W : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => W (σp.symm i) (σq.symm j)

/-- Uniform `leakyFieldStep` across channels commutes identically with every `σ ∈ S_n`. -/
theorem permVec_leakyFieldStep_equivariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (dt lam : ℝ) (x drive : Fin n → ℝ) :
    (fun i => leakyFieldStep dt lam (permVec σ x i) (permVec σ drive i)) =
      permVec σ (fun i => leakyFieldStep dt lam (x i) (drive i)) := by
  funext i
  rfl

/-- Modulated outer-product `hebbianDecayStep` commutes identically with paired `(σp, σq)`
permutations of post-synaptic and pre-synaptic channels. -/
theorem permMat_hebbianDecayStep_equivariant {m n : ℕ}
    (σp : Equiv.Perm (Fin m)) (σq : Equiv.Perm (Fin n))
    (dt lam gamma : ℝ) (W : Fin m → Fin n → ℝ) (post : Fin m → ℝ) (pre : Fin n → ℝ) :
    (fun i j => hebbianDecayStep dt lam (permMat σp σq W i j) gamma
      (permVec σp post i) (permVec σq pre j)) =
    permMat σp σq (fun i j => hebbianDecayStep dt lam (W i j) gamma (post i) (pre j)) := by
  funext i j
  rfl

/-- Matrix-vector readout `∑_j W_{i,j} x_j` commutes identically with paired `(σp, σq)` channel
permutations (reindexing the contraction axis via `Fintype.sum_equiv`). -/
theorem permMat_matvec_equivariant {m n : ℕ}
    (σp : Equiv.Perm (Fin m)) (σq : Equiv.Perm (Fin n))
    (W : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    (fun i => ∑ j : Fin n, permMat σp σq W i j * permVec σq x j) =
      permVec σp (fun i => ∑ k : Fin n, W i k * x k) := by
  funext i
  unfold permMat permVec
  exact Fintype.sum_equiv σq.symm
    (fun j => W (σp.symm i) (σq.symm j) * x (σq.symm j))
    (fun k => W (σp.symm i) k * x k)
    (fun _ => rfl)

/-- `simplexScoreKernel` commutes identically with every motor/token permutation `σ ∈ S_n`. -/
theorem permVec_simplexScoreKernel_equivariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (eps : ℝ) (z : Fin n → ℝ) :
    simplexScoreKernel eps (permVec σ z) = permVec σ (simplexScoreKernel eps z) := by
  funext i
  unfold simplexScoreKernel permVec
  congr 1
  exact Fintype.sum_equiv σ.symm
    (fun j => (max (z (σ.symm j)) eps) ^ 2)
    (fun k => (max (z k) eps) ^ 2)
    (fun _ => rfl)

/-- Order-free symmetric per-channel race emission draw
`[∀ j, pi_j + eps_xi * xi_j ≤ pi_i + eps_xi * xi_i]`, eliminating any privileged index ordering
`0 < 1 < ... < n - 1` across motor wires. -/
noncomputable def symmetricRaceDraw {n : ℕ} (pi xi : Fin n → ℝ) (eps_xi : ℝ) (i : Fin n) : ℝ :=
  if ∀ j : Fin n, pi j + eps_xi * xi j ≤ pi i + eps_xi * xi i then 1 else 0

/-- `symmetricRaceDraw` commutes identically (`0` residual) with every motor permutation `σ ∈ S_n`
on every noise realization `xi`. -/
theorem permVec_symmetricRaceDraw_equivariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (pi xi : Fin n → ℝ) (eps_xi : ℝ) :
    symmetricRaceDraw (permVec σ pi) (permVec σ xi) eps_xi =
      permVec σ (symmetricRaceDraw pi xi eps_xi) := by
  funext i
  unfold symmetricRaceDraw permVec
  dsimp only
  have hiff :
      (∀ j : Fin n, pi (σ.symm j) + eps_xi * xi (σ.symm j) ≤
        pi (σ.symm i) + eps_xi * xi (σ.symm i)) ↔
      (∀ k : Fin n, pi k + eps_xi * xi k ≤
        pi (σ.symm i) + eps_xi * xi (σ.symm i)) := by
    constructor
    · intro h k
      simpa using h (σ k)
    · intro h j
      exact h (σ.symm j)
  by_cases h : ∀ k : Fin n, pi k + eps_xi * xi k ≤ pi (σ.symm i) + eps_xi * xi (σ.symm i)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

/-- Family sum over disconnected recruited pool instances is strictly invariant under unit-index
permutation `σ ∈ S_K`. -/
theorem permVec_familySum_invariant {K : ℕ} {α : Type*} (σ : Equiv.Perm (Fin K))
    (u : Fin K → α) (f : α → ℝ) :
    ∑ k : Fin K, f (u (σ.symm k)) = ∑ k : Fin K, f (u k) :=
  Fintype.sum_equiv σ.symm (fun k => f (u (σ.symm k))) (fun k => f (u k)) (fun _ => rfl)

/-- **Planted Adversary Refutation (`D4` Motor/Token Blindness):** Any distinct hardcoded birth
bias `b0 ≠ b1` on two channels breaks `Equiv.Perm (Fin 2)` equivariance at zero input. -/
theorem asymmetricBias_refutes_perm_equivariance (b0 b1 : ℝ) (hne : b0 ≠ b1) :
    ∃ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ),
      (fun i : Fin 2 => permVec σ x i + if i = 0 then b0 else b1) ≠
        permVec σ (fun i : Fin 2 => x i + if i = 0 then b0 else b1) := by
  refine ⟨Equiv.swap 0 1, fun _ => 0, ?_⟩
  intro heq
  have h0 := congr_fun heq 0
  simp only [permVec, zero_add, ↓reduceIte, Equiv.symm_swap, Equiv.swap_apply_left,
    Fin.one_eq_zero_iff] at h0
  exact hne h0

/-! ## 2. `D_4`-Isotropic 2D Retinotopic Stencil vs. Directed-Shift Adversary -/

/-- Horizontal reflection `(i, j) ↦ (-i, j)` on a 2D periodic receptor sheet `ZMod n × ZMod n`. -/
def torusFlipH {n : ℕ} (u : ZMod n → ZMod n → ℝ) : ZMod n → ZMod n → ℝ :=
  fun i j => u (-i) j

/-- Vertical reflection `(i, j) ↦ (i, -j)` on a 2D periodic receptor sheet `ZMod n × ZMod n`. -/
def torusFlipV {n : ℕ} (u : ZMod n → ZMod n → ℝ) : ZMod n → ZMod n → ℝ :=
  fun i j => u i (-j)

/-- Diagonal transpose `(i, j) ↦ (j, i)` on a 2D periodic receptor sheet `ZMod n × ZMod n`. -/
def torusTranspose {n : ℕ} (u : ZMod n → ZMod n → ℝ) : ZMod n → ZMod n → ℝ :=
  fun i j => u j i

/-- Canonical `D_4`-isotropic 5-point local receptor coupling operator. -/
def d4IsotropicStencil {n : ℕ} (α : ℝ) (u : ZMod n → ZMod n → ℝ) : ZMod n → ZMod n → ℝ :=
  fun i j =>
    (1 - 4 * α) * u i j + α * (u (i + 1) j + u (i - 1) j + u i (j + 1) + u i (j - 1))

/-- `d4IsotropicStencil` commutes identically with horizontal reflection `torusFlipH`. -/
theorem d4IsotropicStencil_flipH_equivariant {n : ℕ} (α : ℝ) (u : ZMod n → ZMod n → ℝ) :
    d4IsotropicStencil α (torusFlipH u) = torusFlipH (d4IsotropicStencil α u) := by
  funext i j
  unfold d4IsotropicStencil torusFlipH
  have h1 : -(i + 1) = -i - 1 := by ring
  have h2 : -(i - 1) = -i + 1 := by ring
  rw [h1, h2]
  ring

/-- `d4IsotropicStencil` commutes identically with vertical reflection `torusFlipV`. -/
theorem d4IsotropicStencil_flipV_equivariant {n : ℕ} (α : ℝ) (u : ZMod n → ZMod n → ℝ) :
    d4IsotropicStencil α (torusFlipV u) = torusFlipV (d4IsotropicStencil α u) := by
  funext i j
  unfold d4IsotropicStencil torusFlipV
  have h1 : -(j + 1) = -j - 1 := by ring
  have h2 : -(j - 1) = -j + 1 := by ring
  rw [h1, h2]
  ring

/-- `d4IsotropicStencil` commutes identically with coordinate transpose `torusTranspose`
(which together with `torusFlipH` generates the full 8-element dihedral group `D_4`). -/
theorem d4IsotropicStencil_transpose_equivariant {n : ℕ} (α : ℝ) (u : ZMod n → ZMod n → ℝ) :
    d4IsotropicStencil α (torusTranspose u) = torusTranspose (d4IsotropicStencil α u) := by
  funext i j
  unfold d4IsotropicStencil torusTranspose
  ring

/-- Convex range invariance: for `0 ≤ α ≤ 1 / 4`, `d4IsotropicStencil α` preserves `[lo, hi]`
pointwise across the entire receptor sheet. -/
theorem d4IsotropicStencil_mem_Icc {n : ℕ} (α lo hi : ℝ) (u : ZMod n → ZMod n → ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4)
    (hu : ∀ i j : ZMod n, lo ≤ u i j ∧ u i j ≤ hi) :
    ∀ i j : ZMod n, lo ≤ d4IsotropicStencil α u i j ∧ d4IsotropicStencil α u i j ≤ hi := by
  intro i j
  unfold d4IsotropicStencil
  have hc : 0 ≤ 1 - 4 * α := by linarith
  obtain ⟨hl0, hh0⟩ := hu i j
  obtain ⟨hl1, hh1⟩ := hu (i + 1) j
  obtain ⟨hl2, hh2⟩ := hu (i - 1) j
  obtain ⟨hl3, hh3⟩ := hu i (j + 1)
  obtain ⟨hl4, hh4⟩ := hu i (j - 1)
  constructor
  · nlinarith
  · nlinarith

/-- Exact total receptor mass conservation across `ZMod n × ZMod n`. -/
theorem d4IsotropicStencil_mass_conserved {n : ℕ} [NeZero n] (α : ℝ)
    (u : ZMod n → ZMod n → ℝ) :
    ∑ i : ZMod n, ∑ j : ZMod n, d4IsotropicStencil α u i j =
      ∑ i : ZMod n, ∑ j : ZMod n, u i j := by
  have shift_row_pos :
      ∑ i : ZMod n, ∑ j : ZMod n, u (i + 1) j = ∑ i : ZMod n, ∑ j : ZMod n, u i j :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
      (fun i => ∑ j : ZMod n, u (i + 1) j) (fun k => ∑ j : ZMod n, u k j) (fun _ => rfl)
  have shift_row_neg :
      ∑ i : ZMod n, ∑ j : ZMod n, u (i - 1) j = ∑ i : ZMod n, ∑ j : ZMod n, u i j :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod n))
      (fun i => ∑ j : ZMod n, u (i - 1) j) (fun k => ∑ j : ZMod n, u k j) (fun _ => rfl)
  have shift_col_pos : ∀ i : ZMod n,
      ∑ j : ZMod n, u i (j + 1) = ∑ j : ZMod n, u i j := fun i =>
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
      (fun j => u i (j + 1)) (fun k => u i k) (fun _ => rfl)
  have shift_col_neg : ∀ i : ZMod n,
      ∑ j : ZMod n, u i (j - 1) = ∑ j : ZMod n, u i j := fun i =>
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod n))
      (fun j => u i (j - 1)) (fun k => u i k) (fun _ => rfl)
  unfold d4IsotropicStencil
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [shift_row_pos, shift_row_neg]
  simp_rw [shift_col_pos, shift_col_neg]
  ring

/-- Hardcoded single-direction spatial shift `(i, j) ↦ u_{i+1, j}`. -/
def directedNorthShift {n : ℕ} (u : ZMod n → ZMod n → ℝ) : ZMod n → ZMod n → ℝ :=
  fun i j => u (i + 1) j

/-- **Planted Adversary Refutation (`D4` Spatial Symmetry):** A hardcoded directional shift
`directedNorthShift` strictly violates `torusFlipH` equivariance on `ZMod 3`. -/
theorem directedNorthShift_refutes_flipH_equivariance :
    ∃ u : ZMod 3 → ZMod 3 → ℝ,
      directedNorthShift (torusFlipH u) ≠ torusFlipH (directedNorthShift u) := by
  let impulse : ZMod 3 → ZMod 3 → ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨impulse, ?_⟩
  intro heq
  have h0 := congr_fun (congr_fun heq 0) 0
  unfold directedNorthShift torusFlipH impulse at h0
  dsimp only at h0
  have hne : (-(0 + 1 : ZMod 3)) ≠ (1 : ZMod 3) := by decide
  rw [if_neg (fun hc => hne hc.1), if_pos ⟨by decide, rfl⟩] at h0
  norm_num at h0

end Physis.Developmental
