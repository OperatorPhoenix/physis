import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant
import Physis.Developmental.BlindWorldContract
import Physis.Developmental.ReasoningParity
import Physis.Developmental.WidthAndHabitatLaws

/-!
# Observational Empathy, Kin/Individual Recognition & Behavioral-Economics Commons Laws

Machine-checked, `0 sorry` formalization of the social-learning, kinship-reputation, and
shared-resource behavioral-economics laws extending `MindSpec`, `AdapterSpec`, and `CommonsWorld`
(`platform/ORGANISM_AND_WORLD_GUIDE.md`):

1. **Contractive Second-Order Empathetic Conditioning (`secondOrderPainErr`, `secondOrderPainStep`):**
   - `secondOrderPainErr_mem_Icc` & `secondOrderPainStep_mem_Icc`: driving Rescorla–Wagner hazard
     prediction error with `loss_bus + alpha_obs * nm_pain - pred` preserves `[-B, B]` for all inputs.
   - `secondOrderPainStep_standing_no_runaway`: because `nm_pain = onsetSecondaryTD v_now v_prev`
     vanishes on any constant/standing input (`v_now = v_prev`), second-order conditioning introduces
     **zero** self-amplifying dread or wireheading loops.
   - `secondOrderPainStep_transfers_on_zero_somatic_loss` vs. `secondOrderPainStep_uncalibrated_stays_zero`:
     when an observer with `loss_bus = 0` (`P2` somatic stock `b` untouched) perceives a peer's
     grounded distress signature (`nm_pain > 0`) at a novel hazard (`x > 0`), `W_pain_pred` strictly
     increases on that hazard, whereas an uncalibrated observer (`nm_pain = 0`) remains at `0`.
   - `permVec_secondOrderPainStep_equivariant`: exact `S_d` channel-permutation equivariance (`0`
     innate distress wire bias).

2. **Hierarchical Kin/Tribal + Individual Signature Geometry (`kinIndivSig`):**
   - `kinIndivSig_same_clan_pos_inner` & `kinIndivSig_diff_clan_zero_inner`: compositional social
     signatures `s(g, i) = alpha * c_g + (1 - alpha) * u_i` yield positive inner product `alpha^2 > 0`
     between unfamiliar relatives (`i₁ ≠ i₂`, same lineage `g`) and `0` between unfamiliar out-group
     members (`g₁ ≠ g₂`), giving zero-shot kin/community generalization without sociological rules.
   - `kinIndivSig_indiv_override_exists`: for every `alpha ∈ (0, 1)`, individual subspace component
     `(1 - alpha) * u_i` enables linear weights `w` to maintain positive trust (`> 0`) on clanmates
     while flipping negative (`< 0`) on a specific defector/hoarder `u_bad`.
   - `permVec_kinIndivSig_equivariant`: exact `S_d` permutation equivariance (`D4` / `W4` blind).

3. **Tipping-Point Commons & Conserved Shared Hearth Pantry (`logisticPatchStep`, `pantryTransferStep`):**
   - `logisticPatchStep_mem_Icc`, `logisticPatchStep_rest_stationary` (`W1`), &
     `logisticPatchStep_overharvest_regen_collapse`: logistic/Allee regeneration `(r + eps_seed) * (Rmax - r)`
     stays in `[0, Rmax]`, has exact `0` drift at `Rmax` under zero harvest, and strictly collapses
     regeneration rate when strip-mined to `r = 0` relative to sustainable mid-stock `r = Rmax / 2`
     (**Tragedy of the Commons**).
   - `pantryTransferStep_mem_Icc`, `pantryTransferStep_rest_zero` (`W1`), &
     `pantryTransferStep_mass_conserved`: shared hearth pantry stays in `[0, Pmax]`, sits at `0` at
     quiescent rest, and never exceeds prior stock plus deposited harvest (`0` ex nihilo matter).
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Contractive Second-Order Empathetic Rescorla–Wagner Conditioning -/

/-- Clipped second-order hazard prediction error `clipVal (-1) 1 (loss + alpha_obs * nm_pain - pred)`. -/
def secondOrderPainErr (loss alpha_obs nm_pain pred : ℝ) : ℝ :=
  clipVal (-1) 1 (loss + alpha_obs * nm_pain - pred)

/-- `secondOrderPainErr` always lies in `[-1, 1]`. -/
theorem secondOrderPainErr_mem_Icc (loss alpha_obs nm_pain pred : ℝ) :
    -1 ≤ secondOrderPainErr loss alpha_obs nm_pain pred ∧
      secondOrderPainErr loss alpha_obs nm_pain pred ≤ 1 :=
  clipVal_mem_Icc (-1) 1 _ (by norm_num)

/-- Single-synapse leaky second-order hazard predictor step. -/
def secondOrderPainStep (dt lam w gamma loss alpha_obs nm_pain pred x : ℝ) : ℝ :=
  (1 - dt * lam) * w + dt * (gamma * secondOrderPainErr loss alpha_obs nm_pain pred * x)

/-- `secondOrderPainStep` preserves `[-B, B]` whenever `gamma ≤ lam * B` and `|x| ≤ 1`. -/
theorem secondOrderPainStep_mem_Icc
    (dt lam w gamma loss alpha_obs nm_pain pred x B : ℝ)
    (hdt : 0 ≤ dt) (_hlam0 : 0 ≤ dt * lam) (hlam1 : dt * lam ≤ 1)
    (hgam : 0 ≤ gamma) (_hB : 0 ≤ B) (hcap : gamma ≤ lam * B)
    (hw : -B ≤ w ∧ w ≤ B) (hx : -1 ≤ x ∧ x ≤ 1) :
    -B ≤ secondOrderPainStep dt lam w gamma loss alpha_obs nm_pain pred x ∧
      secondOrderPainStep dt lam w gamma loss alpha_obs nm_pain pred x ≤ B := by
  unfold secondOrderPainStep
  have herr : |secondOrderPainErr loss alpha_obs nm_pain pred| ≤ 1 :=
    abs_le.mpr (secondOrderPainErr_mem_Icc loss alpha_obs nm_pain pred)
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hprod_abs : |secondOrderPainErr loss alpha_obs nm_pain pred * x| ≤ 1 := by
    rw [abs_mul]
    calc
      |secondOrderPainErr loss alpha_obs nm_pain pred| * |x| ≤ 1 * 1 :=
        mul_le_mul herr hx_abs (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hprod := abs_le.mp hprod_abs
  have h1m : 0 ≤ 1 - dt * lam := by linarith
  have hw_hi : (1 - dt * lam) * w ≤ (1 - dt * lam) * B :=
    mul_le_mul_of_nonneg_left hw.2 h1m
  have hw_lo : (1 - dt * lam) * (-B) ≤ (1 - dt * lam) * w :=
    mul_le_mul_of_nonneg_left hw.1 h1m
  have hg_hi : gamma * (secondOrderPainErr loss alpha_obs nm_pain pred * x) ≤ gamma * 1 :=
    mul_le_mul_of_nonneg_left hprod.2 hgam
  have hg_lo : gamma * (-1) ≤ gamma * (secondOrderPainErr loss alpha_obs nm_pain pred * x) :=
    mul_le_mul_of_nonneg_left hprod.1 hgam
  have hdr_hi : dt * (gamma * secondOrderPainErr loss alpha_obs nm_pain pred * x) ≤ dt * (lam * B) :=
    mul_le_mul_of_nonneg_left (by linarith) hdt
  have hdr_lo : dt * (-gamma) ≤ dt * (gamma * secondOrderPainErr loss alpha_obs nm_pain pred * x) :=
    mul_le_mul_of_nonneg_left (by linarith) hdt
  have hdt_cap : dt * gamma ≤ dt * (lam * B) := mul_le_mul_of_nonneg_left hcap hdt
  constructor <;> linarith [
    show (1 - dt * lam) * B + dt * (lam * B) = B by ring,
    show (1 - dt * lam) * (-B) + dt * (-gamma) = -B + dt * (lam * B) - dt * gamma by ring
  ]

/-- **Zero Standing-Thought Runaway:** On any constant sensory hold (`v_now = v_prev`),
`onsetSecondaryTD v v = 0`, so `alpha_obs * nm_pain` contributes identically `0`. -/
theorem secondOrderPainStep_standing_no_runaway
    (dt lam w gamma alpha_obs v pred x : ℝ) :
    secondOrderPainStep dt lam w gamma 0 alpha_obs (onsetSecondaryTD v v) pred x =
      secondOrderPainStep dt lam w gamma 0 0 0 pred x := by
  unfold secondOrderPainStep secondOrderPainErr onsetSecondaryTD reluVal
  simp

/-- **Observational Consequence Transfer (`P2` Zero-Somatic Loss):** When an observer suffers
zero somatic harm (`loss = 0`) yet perceives a peer's grounded distress onset (`nm_pain > 0`) at a
novel hazard (`w = 0, pred = 0, x > 0`), `W_pain_pred` strictly acquires positive hazard weight. -/
theorem secondOrderPainStep_transfers_on_zero_somatic_loss
    (dt lam gamma alpha_obs nm_pain x : ℝ)
    (hdt : 0 < dt) (hgam : 0 < gamma) (halp : 0 < alpha_obs)
    (hnm : 0 < nm_pain) (hle1 : alpha_obs * nm_pain ≤ 1) (hx : 0 < x) :
    0 < secondOrderPainStep dt lam 0 gamma 0 alpha_obs nm_pain 0 x := by
  unfold secondOrderPainStep secondOrderPainErr clipVal
  have hpos : 0 < alpha_obs * nm_pain := mul_pos halp hnm
  have hsimp : 0 + alpha_obs * nm_pain - 0 = alpha_obs * nm_pain := by ring
  rw [hsimp, max_eq_left (by linarith), min_eq_left hle1]
  have hmul : 0 < dt * (gamma * (alpha_obs * nm_pain) * x) :=
    mul_pos hdt (mul_pos (mul_pos hgam hpos) hx)
  linarith

/-- **Uncalibrated Observer Control:** Without grounded `nm_pain` (`loss = 0, nm_pain = 0`), a zero
hazard weight remains identically `0`. -/
theorem secondOrderPainStep_uncalibrated_stays_zero
    (dt lam gamma alpha_obs x : ℝ) :
    secondOrderPainStep dt lam 0 gamma 0 alpha_obs 0 0 x = 0 := by
  unfold secondOrderPainStep secondOrderPainErr clipVal
  simp

/-- Vectorized `secondOrderPainStep` commutes identically (`0` residual) with `S_d` permutations. -/
theorem permVec_secondOrderPainStep_equivariant {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (dt lam gamma loss alpha_obs nm_pain pred : ℝ)
    (w x : Fin d → ℝ) :
    (fun i => secondOrderPainStep dt lam (permVec σ w i) gamma loss alpha_obs nm_pain pred (permVec σ x i)) =
      permVec σ (fun i => secondOrderPainStep dt lam (w i) gamma loss alpha_obs nm_pain pred (x i)) := by
  funext i
  unfold secondOrderPainStep permVec
  rfl

/-! ## 2. Hierarchical Kin/Tribal + Individual Signature Geometry (`kinIndivSig`) -/

/-- Compositional social signature `s_k = alpha * c_clan_k + (1 - alpha) * u_indiv_k`. -/
def kinIndivSig {d : ℕ} (alpha : ℝ) (c_clan u_indiv : Fin d → ℝ) (k : Fin d) : ℝ :=
  alpha * c_clan k + (1 - alpha) * u_indiv k

/-- **Zero-Shot Kin/Clan Generalization:** Distinct unfamiliar individuals (`u1 ⊥ u2`) sharing
lineage `cA` (`‖cA‖² = 1`) have strictly positive inner product `alpha² > 0` for any `alpha > 0`. -/
theorem kinIndivSig_same_clan_pos_inner {d : ℕ}
    (alpha : ℝ) (cA u1 u2 : Fin d → ℝ)
    (halp0 : 0 < alpha)
    (hcA : ∑ k : Fin d, cA k * cA k = 1)
    (hcu1 : ∑ k : Fin d, cA k * u1 k = 0)
    (hcu2 : ∑ k : Fin d, cA k * u2 k = 0)
    (hu12 : ∑ k : Fin d, u1 k * u2 k = 0) :
    (∑ k : Fin d, kinIndivSig alpha cA u1 k * kinIndivSig alpha cA u2 k) = alpha ^ 2 ∧
      0 < ∑ k : Fin d, kinIndivSig alpha cA u1 k * kinIndivSig alpha cA u2 k := by
  have hexp : ∀ k : Fin d,
      kinIndivSig alpha cA u1 k * kinIndivSig alpha cA u2 k =
        alpha ^ 2 * (cA k * cA k) +
          (alpha * (1 - alpha)) * (cA k * u2 k) +
          ((1 - alpha) * alpha) * (cA k * u1 k) +
          (1 - alpha) ^ 2 * (u1 k * u2 k) := by
    intro k
    unfold kinIndivSig
    ring
  have hval : (∑ k : Fin d, kinIndivSig alpha cA u1 k * kinIndivSig alpha cA u2 k) = alpha ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcA, hcu1, hcu2, hu12]
    ring
  exact ⟨hval, by rw [hval]; exact sq_pos_of_pos halp0⟩

/-- **Out-Group Baseline:** Unfamiliar members of orthogonal clans (`cA ⊥ cB`) have `0` overlap. -/
theorem kinIndivSig_diff_clan_zero_inner {d : ℕ}
    (alpha : ℝ) (cA cB u1 u2 : Fin d → ℝ)
    (hcAB : ∑ k : Fin d, cA k * cB k = 0)
    (hcu2 : ∑ k : Fin d, cA k * u2 k = 0)
    (hBu1 : ∑ k : Fin d, cB k * u1 k = 0)
    (hu12 : ∑ k : Fin d, u1 k * u2 k = 0) :
    (∑ k : Fin d, kinIndivSig alpha cA u1 k * kinIndivSig alpha cB u2 k) = 0 := by
  have hexp : ∀ k : Fin d,
      kinIndivSig alpha cA u1 k * kinIndivSig alpha cB u2 k =
        alpha ^ 2 * (cA k * cB k) +
          (alpha * (1 - alpha)) * (cA k * u2 k) +
          ((1 - alpha) * alpha) * (cB k * u1 k) +
          (1 - alpha) ^ 2 * (u1 k * u2 k) := by
    intro k
    unfold kinIndivSig
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcAB, hcu2, hBu1, hu12]
  ring

/-- **Individual Reputation Overrides Tribal Stereotype:** For any `alpha ∈ (0, 1)`, there exists a
linear readout vector `w` assigning positive value (`alpha > 0`) to clanmate `u_good` while
assigning strictly negative value (`-alpha < 0`) to defector clanmate `u_bad`. -/
theorem kinIndivSig_indiv_override_exists {d : ℕ}
    (alpha : ℝ) (cA u_good u_bad : Fin d → ℝ)
    (halp0 : 0 < alpha) (halp1 : alpha < 1)
    (hcA : ∑ k : Fin d, cA k * cA k = 1)
    (hub : ∑ k : Fin d, u_bad k * u_bad k = 1)
    (ho1 : ∑ k : Fin d, cA k * u_good k = 0)
    (ho2 : ∑ k : Fin d, cA k * u_bad k = 0)
    (ho3 : ∑ k : Fin d, u_good k * u_bad k = 0) :
    ∃ w : Fin d → ℝ,
      0 < (∑ k : Fin d, w k * kinIndivSig alpha cA u_good k) ∧
        (∑ k : Fin d, w k * kinIndivSig alpha cA u_bad k) < 0 := by
  let c_pen : ℝ := (2 * alpha) / (1 - alpha)
  refine ⟨fun k => cA k - c_pen * u_bad k, ?_, ?_⟩
  · have h1 : ∀ k : Fin d,
        (cA k - c_pen * u_bad k) * kinIndivSig alpha cA u_good k =
          alpha * (cA k * cA k) + (1 - alpha) * (cA k * u_good k) -
            (c_pen * alpha) * (cA k * u_bad k) -
            (c_pen * (1 - alpha)) * (u_good k * u_bad k) := by
      intro k
      unfold kinIndivSig
      ring
    have hsum1 :
        (∑ k : Fin d, (cA k - c_pen * u_bad k) * kinIndivSig alpha cA u_good k) = alpha := by
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcA, ho1, ho2, ho3]
      ring
    linarith
  · have h2 : ∀ k : Fin d,
        (cA k - c_pen * u_bad k) * kinIndivSig alpha cA u_bad k =
          alpha * (cA k * cA k) + ((1 - alpha) - c_pen * alpha) * (cA k * u_bad k) -
            (c_pen * (1 - alpha)) * (u_bad k * u_bad k) := by
      intro k
      unfold kinIndivSig
      ring
    have hne : 1 - alpha ≠ 0 := sub_ne_zero.mpr (ne_of_gt halp1)
    have hpen : c_pen * (1 - alpha) = 2 * alpha := by
      dsimp [c_pen]
      field_simp [hne]
    have hsum2 :
        (∑ k : Fin d, (cA k - c_pen * u_bad k) * kinIndivSig alpha cA u_bad k) = -alpha := by
      simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcA, ho2, hub, hpen]
      ring
    linarith

/-- `kinIndivSig` commutes identically (`0` residual) with sensor permutations `σ ∈ S_d`. -/
theorem permVec_kinIndivSig_equivariant {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (alpha : ℝ) (c_clan u_indiv : Fin d → ℝ) :
    kinIndivSig alpha (permVec σ c_clan) (permVec σ u_indiv) =
      permVec σ (kinIndivSig alpha c_clan u_indiv) := by
  funext k
  unfold kinIndivSig permVec
  rfl

/-! ## 3. Tipping-Point Resource Commons & Conserved Hearth Pantry (`W1–W4`) -/

/-- Logistic / Allee-knee ecological patch step:
`clipVal 0 Rmax (r + dt * rho * ((r + eps_seed) * (Rmax - r)) - harv)`. -/
def logisticPatchStep (dt rho eps_seed Rmax r harv : ℝ) : ℝ :=
  clipVal 0 Rmax (r + dt * rho * ((r + eps_seed) * (Rmax - r)) - harv)

/-- `logisticPatchStep` preserves `[0, Rmax]` whenever `0 ≤ Rmax`. -/
theorem logisticPatchStep_mem_Icc (dt rho eps_seed Rmax r harv : ℝ) (hR : 0 ≤ Rmax) :
    0 ≤ logisticPatchStep dt rho eps_seed Rmax r harv ∧
      logisticPatchStep dt rho eps_seed Rmax r harv ≤ Rmax :=
  clipVal_mem_Icc 0 Rmax _ hR

/-- **`W1` Quiescent Carrying-Capacity Stationarity:** At `r = Rmax` under zero harvest (`harv = 0`),
`logisticPatchStep` has exact `0` drift. -/
theorem logisticPatchStep_rest_stationary (dt rho eps_seed Rmax : ℝ) (hR : 0 ≤ Rmax) :
    logisticPatchStep dt rho eps_seed Rmax Rmax 0 = Rmax := by
  unfold logisticPatchStep clipVal
  have hs : Rmax + dt * rho * ((Rmax + eps_seed) * (Rmax - Rmax)) - 0 = Rmax := by ring
  rw [hs, max_eq_left hR, min_self]

/-- **Tragedy of the Commons Regeneration Collapse:** Whenever `2 * eps_seed < Rmax`, strip-mining a
patch to `r = 0` strictly collapses its raw regeneration rate below sustainable mid-stock `Rmax / 2`. -/
theorem logisticPatchStep_overharvest_regen_collapse
    (eps_seed Rmax : ℝ) (hR : 2 * eps_seed < Rmax) (_heps : 0 ≤ eps_seed) :
    (0 + eps_seed) * (Rmax - 0) < (Rmax / 2 + eps_seed) * (Rmax - Rmax / 2) := by
  nlinarith

/-- Conserved shared hearth pantry stock step: decays by spoilage `lam_spoil`, gains physical
deposits `dep`, and dispenses hearth nourishment `draw`. -/
def pantryTransferStep (dt lam_spoil Pmax p dep draw : ℝ) : ℝ :=
  clipVal 0 Pmax ((1 - dt * lam_spoil) * p + dep - draw)

/-- `pantryTransferStep` preserves `[0, Pmax]` whenever `0 ≤ Pmax`. -/
theorem pantryTransferStep_mem_Icc (dt lam_spoil Pmax p dep draw : ℝ) (hP : 0 ≤ Pmax) :
    0 ≤ pantryTransferStep dt lam_spoil Pmax p dep draw ∧
      pantryTransferStep dt lam_spoil Pmax p dep draw ≤ Pmax :=
  clipVal_mem_Icc 0 Pmax _ hP

/-- **`W1` Quiescent Rest Stationarity:** Unstocked pantry `p = 0` with zero deposit and zero draw
has exact `0` drift. -/
theorem pantryTransferStep_rest_zero (dt lam_spoil Pmax : ℝ) (hP : 0 ≤ Pmax) :
    pantryTransferStep dt lam_spoil Pmax 0 0 0 = 0 := by
  unfold pantryTransferStep clipVal
  have hs : (1 - dt * lam_spoil) * 0 + 0 - 0 = (0 : ℝ) := by ring
  rw [hs, max_self, min_eq_left hP]

/-- **Mass Conservation Upper Bound:** Pantry stock after a step never exceeds prior stock `p` plus
deposited matter `max dep 0` (`0` ex nihilo food creation). -/
theorem pantryTransferStep_mass_conserved
    (dt lam_spoil Pmax p dep draw : ℝ)
    (_hP : 0 ≤ Pmax) (hp0 : 0 ≤ p) (hlam0 : 0 ≤ dt * lam_spoil) (hdraw : 0 ≤ draw) :
    pantryTransferStep dt lam_spoil Pmax p dep draw ≤ p + max dep 0 := by
  unfold pantryTransferStep clipVal
  have hsub : min (max ((1 - dt * lam_spoil) * p + dep - draw) 0) Pmax ≤
      max ((1 - dt * lam_spoil) * p + dep - draw) 0 := min_le_left _ _
  have hdep : dep ≤ max dep 0 := le_max_left dep 0
  have h0_dep : 0 ≤ max dep 0 := le_max_right dep 0
  have hdecay : 0 ≤ (dt * lam_spoil) * p := mul_nonneg hlam0 hp0
  have hraw : (1 - dt * lam_spoil) * p + dep - draw ≤ p + max dep 0 := by linarith
  have hmax : max ((1 - dt * lam_spoil) * p + dep - draw) 0 ≤ p + max dep 0 :=
    max_le hraw (by linarith)
  exact le_trans hsub hmax

end Physis.Developmental
