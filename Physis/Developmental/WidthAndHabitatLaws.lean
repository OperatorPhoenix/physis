import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant
import Physis.Developmental.BlindWorldContract
import Physis.Developmental.ReasoningParity

/-!
# Width-Invariant Cortical Scaling, Gram-Orthogonal Spinal Synergies, Evidential Provenance & Persistent Habitat Laws

Machine-checked, `0 sorry` formalization of the four scaling and ecological laws extending the
canonical `MindSpec`, `AdapterSpec`, and `WorldSpec` (`platform/ORGANISM_AND_WORLD_GUIDE.md`):

1. **Dimension-Normalized Cortical & Pool Width Scaling (`widthNormMatVec`, `poolCapNormSum`):**
   - `widthNormMatVec_abs_le` & `widthNormMatVec_mem_Icc`: normalizing cortical projections by
     `1 / d` bounds every output entry strictly inside `[-BW * Bx, BW * Bx]` **independently of
     cortical width `d : ℕ`**, enabling `d_lat = 8 → 16 → 32 → 128` without retuning rational pins.
   - `unnormalizedMatVec_diverges`: **planted adversary theorem** proving that without width
     normalization, unit-bounded inner products exceed any fixed box `M ≥ 0` once `d > M`.
   - `permMat_widthNormMatVec_equivariant` & `poolCapNormSum_mem_Icc`: exact `S_m × S_d`
     equivariance and capacity-independent `[-B, B]` enclosure for normalized pool sums.

2. **Doubly-Orthogonal Spinal Synergy Plasticity (`gramCubic`, `W Wᵀ W = W (Wᵀ W)`):**
   - `gramCubic_eq_colGram`: associativity identity equating row-Gram cubic `(W Wᵀ) W` and
     column-Gram cubic `W (Wᵀ W)`.
   - `gramCubic_frobenius_eq_rowGram_sq`, `gramCubic_frobenius_eq_colGram_sq`, &
     `gramCubic_frobenius_nonneg`: exact Frobenius energy identity
     `⟨W, W Wᵀ W⟩_F = ‖W Wᵀ‖_F² = ‖Wᵀ W‖_F² ≥ 0`.
   - `gramCubic_strict_col_overlap`: whenever two distinct cortical intention columns `j₁ ≠ j₂`
     share nonzero physical actuator overlap `⟨W_{·,j₁}, W_{·,j₂}⟩ ≠ 0`, Gram-cubic dissipation
     strictly exceeds diagonal norm damping — actively pushing redundant cortical channels onto
     orthogonal physical limbs.
   - `permMat_gramCubic_equivariant` & `clippedGramCubicStep_mem_Icc`: exact `S_K × S_d`
     equivariance (`0` residual) and `[-B, B]` synaptic box invariance.

3. **Evidential Vocal Provenance & Consequence-Over-Habit Defeasibility:**
   - `collapsedSumReadout_confounds_provenance` vs. `evidentialDualReadout_separates_provenance`:
     proves that a single vocal projection `W (x_seen + x_inf)` identically confounds direct sight
     `(v, 0)` and multi-hop inference `(0, v)`, whereas dual projections `(W_seen, W_inf)` separate
     provenance while remaining strictly `S_c × S_d`-equivariant (`permMat_evidentialDualReadout_equivariant`).
   - `defeasibleConsequence_vetoes_harm_while_habit_persists`: proves that when predicted hazard
     reaches `dread ≥ 1`, live counterfactual evaluation (`dreadDampedRolloutStep`) zeroes the
     hazardous drive immediately, whereas blind habitual policy inertia (`w_hab * x > 0`) persists.

4. **Conserved Ecological Shelter Entropy & Regenerating Commons (`W1–W4` Habitat Physics):**
   - `shelterIntegrityStep_mem_Icc`, `shelterIntegrityStep_rest_zero`, &
     `shelterIntegrityStep_neglect_strict_decay`: continuous shelter integrity stays in `[0, 1]`,
     sits at exact `0` quiescent rest when unbuilt (`W1` stationarity), and strictly weathers back
     toward `0` whenever untended (`u_tend = 0`).
   - `regeneratingPatchStep_mem_Icc`, `regeneratingPatchStep_rest_stationary`, &
     `regeneratingPatchStep_recovery_strict`: ecological resource patches stay in `[0, Rmax]`, sit
     at exact `Rmax` quiescent carrying capacity under zero harvest (`W1` stationarity), and recover
     strictly after harvest without synthetic trial resets or modulo clocks.
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Width-Invariant Cortical & Pool Normalization -/

/-- Width-normalized matrix-vector readout `(1 / d) * ∑_j W_{i,j} x_j`. -/
noncomputable def widthNormMatVec {m d : ℕ}
    (W : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin m) : ℝ :=
  (1 / (d : ℝ)) * ∑ j : Fin d, W i j * x j

/-- Width-independent magnitude bound: if `|W_{i,j}| ≤ BW` and `|x_j| ≤ Bx`, then
`|widthNormMatVec W x i| ≤ BW * Bx` for **every** positive width `d : ℕ`. -/
theorem widthNormMatVec_abs_le {m d : ℕ} [NeZero d]
    (W : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (BW Bx : ℝ)
    (hBW : 0 ≤ BW) (_hBx : 0 ≤ Bx)
    (hW : ∀ i j, |W i j| ≤ BW) (hx : ∀ j, |x j| ≤ Bx) (i : Fin m) :
    |widthNormMatVec W x i| ≤ BW * Bx := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold widthNormMatVec
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
  have hsum : |∑ j : Fin d, W i j * x j| ≤ (d : ℝ) * (BW * Bx) := by
    calc
      |∑ j : Fin d, W i j * x j|
          ≤ ∑ j : Fin d, |W i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, BW * Bx := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hW i j) (hx j) (abs_nonneg _) hBW
      _ = (d : ℝ) * (BW * Bx) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (1 / (d : ℝ)) * |∑ j : Fin d, W i j * x j|
        ≤ (1 / (d : ℝ)) * ((d : ℝ) * (BW * Bx)) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hd_pos))
    _ = BW * Bx := by
        field_simp [ne_of_gt hd_pos]

/-- Width-independent symmetric interval enclosure `[-BW * Bx, BW * Bx]`. -/
theorem widthNormMatVec_mem_Icc {m d : ℕ} [NeZero d]
    (W : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (BW Bx : ℝ)
    (hBW : 0 ≤ BW) (hBx : 0 ≤ Bx)
    (hW : ∀ i j, |W i j| ≤ BW) (hx : ∀ j, |x j| ≤ Bx) (i : Fin m) :
    -(BW * Bx) ≤ widthNormMatVec W x i ∧ widthNormMatVec W x i ≤ BW * Bx :=
  abs_le.mp (widthNormMatVec_abs_le W x BW Bx hBW hBx hW hx i)

/-- **Planted Adversary Refutation (Unnormalized Width Blow-Up):** Without `1 / d` scaling,
unit-bounded inner products `∑_{j : Fin d} 1 * 1 = d` escape any fixed interval bound `M ≥ 0`. -/
theorem unnormalizedMatVec_diverges (M : ℝ) (_hM : 0 ≤ M) :
    ∃ (d : ℕ), 0 < d ∧ M < |∑ _j : Fin d, (1 : ℝ) * (1 : ℝ)| := by
  let d : ℕ := Nat.floor M + 1
  refine ⟨d, Nat.succ_pos _, ?_⟩
  have hsum : (∑ _j : Fin d, (1 : ℝ) * (1 : ℝ)) = (d : ℝ) := by
    simp
  rw [hsum, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))]
  dsimp [d]
  push_cast
  exact Nat.lt_floor_add_one M

/-- `widthNormMatVec` commutes identically (`0` residual) with paired `(σm, σd)` channel permutations. -/
theorem permMat_widthNormMatVec_equivariant {m d : ℕ}
    (σm : Equiv.Perm (Fin m)) (σd : Equiv.Perm (Fin d))
    (W : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    widthNormMatVec (permMat σm σd W) (permVec σd x) =
      permVec σm (widthNormMatVec W x) := by
  funext i
  unfold widthNormMatVec permVec
  have h := congr_fun (permMat_matvec_equivariant σm σd W x) i
  unfold permVec at h
  rw [h]

/-- Capacity-normalized recruited pool readout `(1 / cap) * ∑_u y_u`. -/
noncomputable def poolCapNormSum {cap : ℕ} (y : Fin cap → ℝ) : ℝ :=
  (1 / (cap : ℝ)) * ∑ u : Fin cap, y u

/-- Capacity-normalized pool aggregation stays inside `[-B, B]` for **every** pool capacity `cap`. -/
theorem poolCapNormSum_mem_Icc {cap : ℕ} [NeZero cap]
    (y : Fin cap → ℝ) (B : ℝ) (_hB : 0 ≤ B) (hy : ∀ u, |y u| ≤ B) :
    -B ≤ poolCapNormSum y ∧ poolCapNormSum y ≤ B := by
  have hc_pos : 0 < (cap : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne cap))
  apply abs_le.mp
  unfold poolCapNormSum
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hc_pos)]
  have hsum : |∑ u : Fin cap, y u| ≤ (cap : ℝ) * B := by
    calc
      |∑ u : Fin cap, y u| ≤ ∑ u : Fin cap, |y u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin cap, B := Finset.sum_le_sum (fun u _ => hy u)
      _ = (cap : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (1 / (cap : ℝ)) * |∑ u : Fin cap, y u|
        ≤ (1 / (cap : ℝ)) * ((cap : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hc_pos))
    _ = B := by field_simp [ne_of_gt hc_pos]

/-! ## 2. Doubly-Orthogonal Spinal Synergy Law (`gramCubic`, `W Wᵀ W = W (Wᵀ W)`) -/

/-- Symmetric Gram-cubic synergy operator `((W Wᵀ) W)_{i,j} = ∑_k (∑_l W_{i,l} W_{k,l}) W_{k,j}`. -/
def gramCubic {K d : ℕ} (W : Fin K → Fin d → ℝ) (i : Fin K) (j : Fin d) : ℝ :=
  ∑ k : Fin K, (∑ l : Fin d, W i l * W k l) * W k j

/-- Associativity duality: row-Gram cubic `(W Wᵀ) W` equals column-Gram cubic `W (Wᵀ W)`. -/
theorem gramCubic_eq_colGram {K d : ℕ} (W : Fin K → Fin d → ℝ) (i : Fin K) (j : Fin d) :
    gramCubic W i j = ∑ l : Fin d, W i l * (∑ k : Fin K, W k l * W k j) := by
  unfold gramCubic
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by ring))

/-- Exact row-Gram Frobenius identity: `⟨W, gramCubic W⟩_F = ∑_{i,k} (∑_l W_{i,l} W_{k,l})²`. -/
theorem gramCubic_frobenius_eq_rowGram_sq {K d : ℕ} (W : Fin K → Fin d → ℝ) :
    (∑ i : Fin K, ∑ j : Fin d, W i j * gramCubic W i j) =
      ∑ i : Fin K, ∑ k : Fin K, (∑ l : Fin d, W i l * W k l) ^ 2 := by
  unfold gramCubic
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hterm : ∀ j : Fin d,
      W i j * ((∑ l : Fin d, W i l * W k l) * W k j) =
        (∑ l : Fin d, W i l * W k l) * (W i j * W k j) := fun _ => by ring
  simp_rw [hterm, ← Finset.mul_sum, sq]

/-- Exact column-Gram Frobenius identity: `⟨W, gramCubic W⟩_F = ∑_{j,l} (∑_i W_{i,j} W_{i,l})²`. -/
theorem gramCubic_frobenius_eq_colGram_sq {K d : ℕ} (W : Fin K → Fin d → ℝ) :
    (∑ i : Fin K, ∑ j : Fin d, W i j * gramCubic W i j) =
      ∑ j : Fin d, ∑ l : Fin d, (∑ i : Fin K, W i j * W i l) ^ 2 := by
  have h1 : ∀ i : Fin K,
      (∑ j : Fin d, W i j * gramCubic W i j) =
        ∑ j : Fin d, ∑ l : Fin d, (W i j * W i l) * (∑ k : Fin K, W k l * W k j) := by
    intro i
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [gramCubic_eq_colGram, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Finset.sum_mul]
  have hsym : (∑ k : Fin K, W k l * W k j) = ∑ i : Fin K, W i j * W i l :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hsym, sq]

/-- Unconditional Frobenius dissipativity `0 ≤ ⟨W, gramCubic W⟩_F`. -/
theorem gramCubic_frobenius_nonneg {K d : ℕ} (W : Fin K → Fin d → ℝ) :
    0 ≤ ∑ i : Fin K, ∑ j : Fin d, W i j * gramCubic W i j := by
  rw [gramCubic_frobenius_eq_colGram_sq]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Whenever two distinct cortical action columns `j₁ ≠ j₂` have nonzero physical limb overlap
`∑_i W_{i,j₁} W_{i,j₂} ≠ 0`, Gram-cubic dissipation strictly exceeds diagonal column-norm damping. -/
theorem gramCubic_strict_col_overlap {K d : ℕ} (W : Fin K → Fin d → ℝ)
    (j1 j2 : Fin d) (hne : j1 ≠ j2)
    (hoverlap : ∑ i : Fin K, W i j1 * W i j2 ≠ 0) :
    (∑ j : Fin d, (∑ i : Fin K, W i j * W i j) ^ 2) <
      ∑ i : Fin K, ∑ j : Fin d, W i j * gramCubic W i j := by
  rw [gramCubic_frobenius_eq_colGram_sq]
  have hpos : 0 < (∑ i : Fin K, W i j1 * W i j2) ^ 2 := sq_pos_of_ne_zero hoverlap
  have hsub : ∀ j : Fin d,
      (∑ i : Fin K, W i j * W i j) ^ 2 ≤
        ∑ l : Fin d, (∑ i : Fin K, W i j * W i l) ^ 2 := fun j =>
    Finset.single_le_sum (f := fun l : Fin d => (∑ i : Fin K, W i j * W i l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hstrict_j1 :
      (∑ i : Fin K, W i j1 * W i j1) ^ 2 <
        ∑ l : Fin d, (∑ i : Fin K, W i j1 * W i l) ^ 2 := by
    have hpair : ({j1, j2} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle_univ := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l : Fin d => (∑ i : Fin K, W i j1 * W i l) ^ 2) hpair (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hne] at hle_univ
    linarith
  exact Finset.sum_lt_sum (fun j _ => hsub j) ⟨j1, Finset.mem_univ j1, hstrict_j1⟩

/-- `gramCubic` commutes identically (`0` residual) with paired `(σK, σd)` permutations. -/
theorem permMat_gramCubic_equivariant {K d : ℕ}
    (σK : Equiv.Perm (Fin K)) (σd : Equiv.Perm (Fin d))
    (W : Fin K → Fin d → ℝ) :
    gramCubic (permMat σK σd W) = permMat σK σd (gramCubic W) := by
  funext i j
  unfold gramCubic permMat
  refine Fintype.sum_equiv σK.symm
    (fun k => (∑ l : Fin d, W (σK.symm i) (σd.symm l) * W (σK.symm k) (σd.symm l)) * W (σK.symm k) (σd.symm j))
    (fun k' => (∑ l' : Fin d, W (σK.symm i) l' * W k' l') * W k' (σd.symm j))
    (fun k => ?_)
  congr 1
  exact Fintype.sum_equiv σd.symm
    (fun l => W (σK.symm i) (σd.symm l) * W (σK.symm k) (σd.symm l))
    (fun l' => W (σK.symm i) l' * W (σK.symm k) l')
    (fun _ => rfl)

/-- Clipped Gram-cubic + Hebbian decay step preserves `[-B, B]` whenever `gamma_hebb + gamma_orth ≤ lam * B`. -/
theorem clippedGramCubicStep_mem_Icc (dt lam w gamma_h drive_h gamma_o g_cubic B : ℝ)
    (hdt : 0 ≤ dt) (_hlam0 : 0 ≤ dt * lam) (hlam1 : dt * lam ≤ 1)
    (hgh : 0 ≤ gamma_h) (hgo : 0 ≤ gamma_o) (_hB : 0 ≤ B)
    (hcap : gamma_h + gamma_o ≤ lam * B)
    (hw : -B ≤ w ∧ w ≤ B) (hdh : -1 ≤ drive_h ∧ drive_h ≤ 1) :
    -B ≤ (1 - dt * lam) * w + dt * (gamma_h * drive_h - gamma_o * clipVal (-1) 1 g_cubic) ∧
      (1 - dt * lam) * w + dt * (gamma_h * drive_h - gamma_o * clipVal (-1) 1 g_cubic) ≤ B := by
  have hc := clipVal_mem_Icc (-1) 1 g_cubic (by norm_num)
  have h1m : 0 ≤ 1 - dt * lam := by linarith
  have hdt_cap : dt * (gamma_h + gamma_o) ≤ dt * (lam * B) :=
    mul_le_mul_of_nonneg_left hcap hdt
  have hw_hi : (1 - dt * lam) * w ≤ (1 - dt * lam) * B :=
    mul_le_mul_of_nonneg_left hw.2 h1m
  have hw_lo : (1 - dt * lam) * (-B) ≤ (1 - dt * lam) * w :=
    mul_le_mul_of_nonneg_left hw.1 h1m
  have hdh_hi : gamma_h * drive_h ≤ gamma_h * 1 :=
    mul_le_mul_of_nonneg_left hdh.2 hgh
  have hdh_lo : gamma_h * (-1) ≤ gamma_h * drive_h :=
    mul_le_mul_of_nonneg_left hdh.1 hgh
  have hgo_hi : gamma_o * (-1) ≤ gamma_o * clipVal (-1) 1 g_cubic :=
    mul_le_mul_of_nonneg_left hc.1 hgo
  have hgo_lo : gamma_o * clipVal (-1) 1 g_cubic ≤ gamma_o * 1 :=
    mul_le_mul_of_nonneg_left hc.2 hgo
  have hdr_hi : dt * (gamma_h * drive_h - gamma_o * clipVal (-1) 1 g_cubic) ≤ dt * (gamma_h + gamma_o) :=
    mul_le_mul_of_nonneg_left (by linarith) hdt
  have hdr_lo : dt * (-(gamma_h + gamma_o)) ≤ dt * (gamma_h * drive_h - gamma_o * clipVal (-1) 1 g_cubic) :=
    mul_le_mul_of_nonneg_left (by linarith) hdt
  constructor <;> linarith [show (1 - dt * lam) * B + dt * (lam * B) = B by ring,
    show (1 - dt * lam) * (-B) + dt * (-(gamma_h + gamma_o)) = -B + dt * (lam * B) - dt * (gamma_h + gamma_o) by ring]

/-! ## 3. Evidential Vocal Provenance & Consequence-Over-Habit Defeasibility -/

/-- Single collapsed vocal readout `W (x_seen + x_inf)` summing epistemic sources before projection. -/
def collapsedSumReadout {c d : ℕ} (W : Fin c → Fin d → ℝ)
    (x_seen x_inf : Fin d → ℝ) (i : Fin c) : ℝ :=
  ∑ j : Fin d, W i j * (x_seen j + x_inf j)

/-- Dual evidential vocal readout `W_seen x_seen + W_inf x_inf` preserving epistemic provenance. -/
def evidentialDualReadout {c d : ℕ} (W_seen W_inf : Fin c → Fin d → ℝ)
    (x_seen x_inf : Fin d → ℝ) (i : Fin c) : ℝ :=
  (∑ j : Fin d, W_seen i j * x_seen j) + (∑ j : Fin d, W_inf i j * x_inf j)

/-- **Planted Confound Theorem:** A single collapsed matrix `W (x_seen + x_inf)` produces the
identical vocal drive on direct sight `(v, 0)` and pure inference `(0, v)`. -/
theorem collapsedSumReadout_confounds_provenance {c d : ℕ}
    (W : Fin c → Fin d → ℝ) (v : Fin d → ℝ) :
    collapsedSumReadout W v (fun _ => 0) = collapsedSumReadout W (fun _ => 0) v := by
  funext i
  unfold collapsedSumReadout
  simp

/-- **Evidential Provenance Separation:** Dual projections `(W_seen, W_inf)` strictly separate
direct sight `(v, 0)` from pure inference `(0, v)` whenever `W_seen v ≠ W_inf v`. -/
theorem evidentialDualReadout_separates_provenance {c d : ℕ}
    (W_seen W_inf : Fin c → Fin d → ℝ) (v : Fin d → ℝ)
    (hsep : (fun i => ∑ j : Fin d, W_seen i j * v j) ≠ (fun i => ∑ j : Fin d, W_inf i j * v j)) :
    evidentialDualReadout W_seen W_inf v (fun _ => 0) ≠
      evidentialDualReadout W_seen W_inf (fun _ => 0) v := by
  intro heq
  apply hsep
  funext i
  have hi := congr_fun heq i
  unfold evidentialDualReadout at hi
  simp at hi
  exact hi

/-- `evidentialDualReadout` commutes identically (`0` residual) with `S_c × S_d` permutations. -/
theorem permMat_evidentialDualReadout_equivariant {c d : ℕ}
    (σc : Equiv.Perm (Fin c)) (σd : Equiv.Perm (Fin d))
    (W_seen W_inf : Fin c → Fin d → ℝ) (x_seen x_inf : Fin d → ℝ) :
    evidentialDualReadout (permMat σc σd W_seen) (permMat σc σd W_inf)
        (permVec σd x_seen) (permVec σd x_inf) =
      permVec σc (evidentialDualReadout W_seen W_inf x_seen x_inf) := by
  funext i
  unfold evidentialDualReadout permVec
  have hs := congr_fun (permMat_matvec_equivariant σc σd W_seen x_seen) i
  have hi := congr_fun (permMat_matvec_equivariant σc σd W_inf x_inf) i
  unfold permVec at hs hi
  rw [hs, hi]

/-- **Defeasible Consequence Evaluation vs. Habitual Inertia:** When predicted hazard reaches
`dread ≥ 1`, live counterfactual evaluation (`dreadDampedRolloutStep`) zeroes incoming rollout
drive `(1 - dt * lam) * s_cur`, whereas a purely habitual policy term `w_hab * x > 0` continues
to emit positive drive blind to the hazard. -/
theorem defeasibleConsequence_vetoes_harm_while_habit_persists
    (dt lam s_cur s_next dread w_hab x : ℝ)
    (hdread : 1 ≤ dread) (hhab : 0 < w_hab * x) :
    dreadDampedRolloutStep dt lam s_cur s_next dread = (1 - dt * lam) * s_cur ∧ 0 < w_hab * x := by
  refine ⟨?_, hhab⟩
  unfold dreadDampedRolloutStep leakyFieldStep
  have hc : clipVal 0 1 dread = 1 := by
    unfold clipVal
    rw [max_eq_left (by linarith), min_eq_right hdread]
  rw [hc]
  ring

/-! ## 4. Conserved Ecological Shelter Entropy & Regenerating Commons (`W1–W4`) -/

/-- Continuous shelter integrity update: weathers toward `0` at rate `lam_wear` and builds toward
`1` under physical tending effort `u_tend ≥ 0`. -/
def shelterIntegrityStep (dt lam_wear rho_rep s u_tend : ℝ) : ℝ :=
  clipVal 0 1 ((1 - dt * lam_wear) * s + dt * rho_rep * u_tend)

/-- `shelterIntegrityStep` preserves `[0, 1]`. -/
theorem shelterIntegrityStep_mem_Icc (dt lam_wear rho_rep s u_tend : ℝ) :
    0 ≤ shelterIntegrityStep dt lam_wear rho_rep s u_tend ∧
      shelterIntegrityStep dt lam_wear rho_rep s u_tend ≤ 1 :=
  clipVal_mem_Icc 0 1 _ (by norm_num)

/-- **`W1` Quiescent Rest Stationarity:** Unbuilt shelter `s = 0` under zero tending `u_tend = 0`
has exact `0` drift (`shelterIntegrityStep = 0`). -/
theorem shelterIntegrityStep_rest_zero (dt lam_wear rho_rep : ℝ) :
    shelterIntegrityStep dt lam_wear rho_rep 0 0 = 0 := by
  unfold shelterIntegrityStep clipVal
  simp

/-- **Real Entropy Under Neglect:** Any built shelter `0 < s ≤ 1` left untended (`u_tend = 0`)
strictly weathers (`shelter⁺ < s`) whenever `0 < dt * lam_wear ≤ 1`. -/
theorem shelterIntegrityStep_neglect_strict_decay (dt lam_wear rho_rep s : ℝ)
    (hlam0 : 0 < dt * lam_wear) (hlam1 : dt * lam_wear ≤ 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    shelterIntegrityStep dt lam_wear rho_rep s 0 < s := by
  unfold shelterIntegrityStep clipVal
  have hval0 : 0 ≤ (1 - dt * lam_wear) * s + dt * rho_rep * 0 := by nlinarith
  have hval_lt : (1 - dt * lam_wear) * s + dt * rho_rep * 0 < s := by nlinarith
  have hval1 : (1 - dt * lam_wear) * s + dt * rho_rep * 0 ≤ 1 := by linarith
  rw [max_eq_left hval0, min_eq_left hval1]
  exact hval_lt

/-- Continuous ecological patch resource update: saturating recovery toward carrying capacity
`Rmax` at rate `rho_reg` minus physical harvest `harv`. -/
def regeneratingPatchStep (dt rho_reg Rmax r harv : ℝ) : ℝ :=
  clipVal 0 Rmax (r + dt * rho_reg * (Rmax - r) - harv)

/-- `regeneratingPatchStep` preserves `[0, Rmax]` whenever `0 ≤ Rmax`. -/
theorem regeneratingPatchStep_mem_Icc (dt rho_reg Rmax r harv : ℝ) (hR : 0 ≤ Rmax) :
    0 ≤ regeneratingPatchStep dt rho_reg Rmax r harv ∧
      regeneratingPatchStep dt rho_reg Rmax r harv ≤ Rmax :=
  clipVal_mem_Icc 0 Rmax _ hR

/-- **`W1` Quiescent Carrying-Capacity Stationarity:** At full carrying capacity `r = Rmax` under
zero harvest `harv = 0`, patch stock has exact `0` drift (`regeneratingPatchStep = Rmax`). -/
theorem regeneratingPatchStep_rest_stationary (dt rho_reg Rmax : ℝ) (hR : 0 ≤ Rmax) :
    regeneratingPatchStep dt rho_reg Rmax Rmax 0 = Rmax := by
  unfold regeneratingPatchStep clipVal
  have hsimp : Rmax + dt * rho_reg * (Rmax - Rmax) - 0 = Rmax := by ring
  rw [hsimp, max_eq_left hR, min_self]

/-- **Reset-Free Ecological Recovery:** Any depleted patch `0 ≤ r < Rmax` under zero harvest
(`harv = 0`) strictly regenerates (`r < r⁺`) whenever `0 < dt * rho_reg ≤ 1`. -/
theorem regeneratingPatchStep_recovery_strict (dt rho_reg Rmax r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < Rmax)
    (hreg0 : 0 < dt * rho_reg) (hreg1 : dt * rho_reg ≤ 1) :
    r < regeneratingPatchStep dt rho_reg Rmax r 0 := by
  unfold regeneratingPatchStep clipVal
  have hgt : r < r + dt * rho_reg * (Rmax - r) - 0 := by nlinarith
  have hle : r + dt * rho_reg * (Rmax - r) - 0 ≤ Rmax := by nlinarith
  have hge0 : 0 ≤ r + dt * rho_reg * (Rmax - r) - 0 := by linarith
  rw [max_eq_left hge0, min_eq_left hle]
  exact hgt

end Physis.Developmental
