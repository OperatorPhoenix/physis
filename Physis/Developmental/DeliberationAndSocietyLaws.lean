import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant
import Physis.Developmental.BlindWorldContract
import Physis.Developmental.ReasoningParity
import Physis.Developmental.WidthAndHabitatLaws
import Physis.Developmental.SocialCommonsLaws
import Physis.Developmental.EmbodiedChartLaws

/-!
# Active Counterfactual Branch Veto, Monomial Slot-Action Orthogonality, Weber Sleep Equilibrium & Multi-Agent Rationing Laws

Machine-checked, `0 sorry` formalization of the signed counterfactual branch-veto, non-negative
orthogonal slot-action basis, Weber-calibrated homeostatic sleep-consolidation equilibrium, and
symmetric proportional multi-agent conserved-matter rationing laws extending `MindSpec`,
`EmbodiedCommonsWorld`, and `EmbodiedScenario` (`platform/ORGANISM_AND_WORLD_GUIDE.md`):

1. **Signed Counterfactual Branch Veto vs. Passive Dread Attenuation (`signedBranchValence`):**
   - `passiveDread_cannot_veto_positive_habit`: passive rollout damping `(1 - d) * r` with `d ∈ [0, 1]`
     and `r ≥ 0` stays non-negative and therefore can never reduce motor drive below an existing
     positive habitual bias `h > 0` (`R2L-103` / `STRESS-5` diagnosis).
   - `signedBranchValence_mem_Icc`, `permVec_signedBranchValence_equivariant` *(definitional `rfl`
     anchor)*, `signedBranchValence_safe_nonneg`, & `signedCounterfactualVeto_overrides_positive_habit`:
     scoring counterfactual branches by signed net valence `clipVal (-2) 2 (r_rew - gamma_d * d)`
     stays inside `[-2, 2]`, commutes with `S_B` slot permutations to `0` residual, remains
     non-negative on safe branches (`d = 0, r_rew ≥ 0`), and drives total motor score strictly `< 0`
     whenever counterfactual dread outweighs habitual inertia `h < g_cf * w_sa * (gamma_d * d)`.

2. **Non-Negative Orthogonal Slot-Action Disjoint Support (`nonneg_orthogonal_disjoint_support`):**
   - Two non-negative slot-action vectors `u, v ≥ 0` with zero inner product `∑_i u_i v_i = 0` have
     strictly disjoint action support (`u_i = 0 ∨ v_i = 0` at every coordinate `i`), certifying that
     Gram-cubic orthogonalization on rectified slot-action weights separates candidate motor branches
     without discrete `argmax`, `one_hot`, or index scripting.

3. **Weber-Calibrated Adult Sleep-Consolidation Equilibrium (`r_pay = 3/4, th_slp = 3/16`):**
   - Credits `HavingVsReadingModern.weber_continuous_grazing_ceiling_lt_half` (`C / (eps + 2C) < 1/2`
     under steady continuous grazing, `STRESS-1` root cause).
   - `weberCalibratedSleep_box_four_preserved`: raising `r_pay` from `1/2` to `3/4` preserves the
     upper metabolic boundary `b ≤ 4` for both unit and integrity-coupled (`I ∈ [0, 1]`) stocks
     because `(3/4) * pay_bus ≤ 3/4 < 4/5 ≤ (4 / (4 + 1)) * effort`.
   - `weberCalibratedSleep_unlocks_lush_adult_sleep` & `weberCalibratedSleep_locks_out_scarcity`:
     under lush continuous Weber grazing (`1/3 ≤ pay_bus`, `1 ≤ effort ≤ 5/4`), steady-state `b`
     satisfies `1/4 ≤ b` (`reluVal (b - 3/16) > 0`, unlocking adult `s_gate` sleep distillation and
     `I_int` healing), whereas under depleted scarcity (`pay_bus ≤ 1/5`, `1 ≤ effort`), steady-state
     `b ≤ 3/17 < 3/16` (`reluVal (b - 3/16) = 0`, keeping starving organisms awake).

4. **Symmetric Multi-Agent Conserved Cell Rationing (`proportionalCellGrant`):**
   - `proportionalCellRation_bounds_and_mass_conserved` & `permVec_proportionalCellGrant_equivariant`:
     simultaneous `N`-agent contention on a conserved spatial cell (`food_grid` or `block_grid`) via
     proportional scaling `min(1, S / ∑_j d_j)` guarantees `S⁺ ≥ 0`, `0 ≤ grant_i ≤ d_i`, exact
     total mass conservation `S⁺ + ∑_i (carry_i + grant_i) = S + ∑_i carry_i`, and exact `0`-residual
     agent-permutation symmetry (`0` index-order priority bias).
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Signed Counterfactual Branch Veto (`signedBranchValence`) -/

/-- Signed counterfactual branch valence `clipVal (-2) 2 (r_rew - gamma_d * d)` combining expected
branch reward `r_rew` with active dread veto `-gamma_d * d`. -/
def signedBranchValence (r_rew d gamma_d : ℝ) : ℝ :=
  clipVal (-2) 2 (r_rew - gamma_d * d)

/-- `signedBranchValence` stays inside `[-2, 2]` for all real inputs. -/
theorem signedBranchValence_mem_Icc (r_rew d gamma_d : ℝ) :
    -2 ≤ signedBranchValence r_rew d gamma_d ∧ signedBranchValence r_rew d gamma_d ≤ 2 :=
  clipVal_mem_Icc (-2) 2 (r_rew - gamma_d * d) (by norm_num)

/-- `signedBranchValence` commutes identically (`0` residual) with `S_B` counterfactual-slot permutations. -/
theorem permVec_signedBranchValence_equivariant {B : ℕ}
    (σ : Equiv.Perm (Fin B)) (r_rew d : Fin B → ℝ) (gamma_d : ℝ) :
    permVec σ (fun s => signedBranchValence (r_rew s) (d s) gamma_d) =
      fun s => signedBranchValence (permVec σ r_rew s) (permVec σ d s) gamma_d := by
  funext _
  rfl

/-- On a zero-dread branch (`d = 0`) with non-negative expected reward `0 ≤ r_rew`,
`signedBranchValence` is non-negative (never spuriously inhibits safe play). -/
theorem signedBranchValence_safe_nonneg (r_rew gamma_d : ℝ) (hr : 0 ≤ r_rew) :
    0 ≤ signedBranchValence r_rew 0 gamma_d := by
  unfold signedBranchValence clipVal
  have h0 : 0 ≤ r_rew - gamma_d * 0 := by linarith
  exact le_min (le_trans h0 (le_max_left _ _)) (by norm_num)

/-- **Passive-Dread Veto Impossibility (`R2L-103` / `STRESS-5` Diagnosis):** Pure multiplicative
attenuation `(1 - d) * r` (`0 ≤ d ≤ 1`, `0 ≤ r`) remains non-negative and can never drive total
motor score below a positive habitual drive `h > 0`. -/
theorem passiveDread_cannot_veto_positive_habit
    (h g_cf w_sa d r : ℝ)
    (hh : 0 < h) (hg : 0 ≤ g_cf) (hw : 0 ≤ w_sa) (hr : 0 ≤ r) (hd : 0 ≤ d ∧ d ≤ 1) :
    h ≤ h + g_cf * (w_sa * ((1 - d) * r)) ∧ 0 < h + g_cf * (w_sa * ((1 - d) * r)) := by
  have h1m : 0 ≤ 1 - d := by linarith [hd.2]
  have hterm : 0 ≤ g_cf * (w_sa * ((1 - d) * r)) :=
    mul_nonneg hg (mul_nonneg hw (mul_nonneg h1m hr))
  exact ⟨by linarith, by linarith⟩

/-- **Active Signed Counterfactual Habit Override:** When counterfactual branch dread satisfies
`0 < gamma_d * d ≤ 2` and outweighs habitual motor bias `h < g_cf * (w_sa * (gamma_d * d))`,
`signedBranchValence` drives total motor score strictly negative (`< 0`), overriding blind habit. -/
theorem signedCounterfactualVeto_overrides_positive_habit
    (h g_cf w_sa gamma_d d : ℝ)
    (hgd_pos : 0 < gamma_d * d) (hgd_le : gamma_d * d ≤ 2)
    (hveto : h < g_cf * (w_sa * (gamma_d * d))) :
    h + g_cf * (w_sa * signedBranchValence 0 d gamma_d) < 0 := by
  unfold signedBranchValence clipVal
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  linarith [show g_cf * (w_sa * (0 - gamma_d * d)) = -(g_cf * (w_sa * (gamma_d * d))) by ring]

/-! ## 2. Non-Negative Orthogonal Slot-Action Disjoint Support -/

/-- **Monomial Disjoint-Support Law:** Any two non-negative slot-action vectors `u, v ≥ 0` with
zero inner product `∑_i u_i v_i = 0` have disjoint support (`u_i = 0 ∨ v_i = 0` for all `i`). -/
theorem nonneg_orthogonal_disjoint_support {d : ℕ}
    (u v : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (horth : ∑ i : Fin d, u i * v i = 0) (i : Fin d) :
    u i = 0 ∨ v i = 0 := by
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ u j * v j :=
    fun j _ => mul_nonneg (hu j) (hv j)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp horth
  exact mul_eq_zero.mp (hzero i (Finset.mem_univ i))

/-! ## 3. Weber-Calibrated Homeostatic Sleep Equilibrium (`r_pay = 3/4, th_slp = 3/16`) -/

/-- **Upper-Boundary `[0, 4]` Box Preservation Under `r_pay = 3/4`:** At the upper metabolic ceiling
`b = 4` (`kb = 1`), `jointMotiveForce I 4 1 * effort = (4/5) * I * effort ≥ (3/4) * I * pay_bus`,
preserving `b⁺ ≤ 4` for all `0 ≤ dt`, `I ∈ [0, 1]`, `1 ≤ effort`, and `pay_bus ≤ 1`. -/
theorem weberCalibratedSleep_box_four_preserved
    (dt effort pay_bus I : ℝ)
    (hdt : 0 ≤ dt) (hI0 : 0 ≤ I) (_hI1 : I ≤ 1)
    (heff : 1 ≤ effort) (hpay : pay_bus ≤ 1) :
    4 - dt * (jointMotiveForce I 4 1 * effort) + dt * ((3 / 4 : ℝ) * (I * pay_bus)) ≤ 4 := by
  unfold jointMotiveForce motiveForce
  have hphi : (4 : ℝ) / (4 + 1) = 4 / 5 := by norm_num
  rw [hphi]
  have hdtI : 0 ≤ dt * I := mul_nonneg hdt hI0
  have hburn : (4 / 5 : ℝ) * (dt * I) ≤ dt * (I * (4 / 5) * effort) := by
    nlinarith
  have hin : dt * ((3 / 4 : ℝ) * (I * pay_bus)) ≤ (3 / 4 : ℝ) * (dt * I) := by
    nlinarith
  linarith

/-- **Lush Continuous-Grazing Adult Sleep Unlock (`STRESS-1` Resolution):** Under calibrated
`r_pay = 3/4` and sleep threshold `th_slp = 3/16`, any lush Weber grazing equilibrium
(`1/3 ≤ pay_bus`, `1 ≤ effort ≤ 5/4`, `(b / (b + 1)) * effort = (3/4) * pay_bus`) satisfies
`1/4 ≤ b` and strictly activates `reluVal (b - 3/16) > 0`. -/
theorem weberCalibratedSleep_unlocks_lush_adult_sleep
    (b effort pay_bus : ℝ)
    (hb : 0 ≤ b) (_heff1 : 1 ≤ effort) (heff2 : effort ≤ 5 / 4)
    (hpay : 1 / 3 ≤ pay_bus)
    (heq : (b / (b + 1)) * effort = (3 / 4 : ℝ) * pay_bus) :
    1 / 4 ≤ b ∧ 0 < reluVal (b - 3 / 16) := by
  have hbp1 : 0 < b + 1 := by linarith
  have hmul : b * effort = (3 / 4 : ℝ) * pay_bus * (b + 1) := by
    have h1 := congrArg (fun z => z * (b + 1)) heq
    have hdiv : b / (b + 1) * effort * (b + 1) = b * effort := by
      field_simp [ne_of_gt hbp1]
    linarith
  have hlo : (1 / 4 : ℝ) * (b + 1) ≤ (3 / 4 : ℝ) * pay_bus * (b + 1) := by
    nlinarith
  have hhi : b * effort ≤ (5 / 4 : ℝ) * b := by
    nlinarith
  have hb_ge : 1 / 4 ≤ b := by linarith
  refine ⟨hb_ge, ?_⟩
  unfold reluVal
  exact lt_of_lt_of_le (by linarith) (le_max_left (b - 3 / 16) 0)

/-- **Scarcity Sleep Lockout Preserved:** Under depleted scarcity (`pay_bus ≤ 1/5`, `1 ≤ effort`),
any equilibrium `(b / (b + 1)) * effort = (3/4) * pay_bus` satisfies `b ≤ 3/17 < 3/16`, keeping
`reluVal (b - 3/16) = 0` so hungry organisms forage rather than sleeping. -/
theorem weberCalibratedSleep_locks_out_scarcity
    (b effort pay_bus : ℝ)
    (hb : 0 ≤ b) (heff : 1 ≤ effort) (hpay : pay_bus ≤ 1 / 5)
    (heq : (b / (b + 1)) * effort = (3 / 4 : ℝ) * pay_bus) :
    b ≤ 3 / 17 ∧ reluVal (b - 3 / 16) = 0 := by
  have hbp1 : 0 < b + 1 := by linarith
  have hmul : b * effort = (3 / 4 : ℝ) * pay_bus * (b + 1) := by
    have h1 := congrArg (fun z => z * (b + 1)) heq
    have hdiv : b / (b + 1) * effort * (b + 1) = b * effort := by
      field_simp [ne_of_gt hbp1]
    linarith
  have hlo : b ≤ b * effort := by nlinarith
  have hhi : (3 / 4 : ℝ) * pay_bus * (b + 1) ≤ (3 / 20 : ℝ) * (b + 1) := by
    nlinarith
  have hb_le : b ≤ 3 / 17 := by linarith
  refine ⟨hb_le, ?_⟩
  unfold reluVal
  exact max_eq_right (by linarith)

/-! ## 4. Symmetric Proportional Multi-Agent Conserved Matter Rationing -/

/-- Proportional cell-rationing scale `min(1, S / D)` when total demand `D > 0`, else `0`. -/
noncomputable def proportionalRationScale (S D : ℝ) : ℝ :=
  if 0 < D then min 1 (S / D) else 0

/-- Per-agent conserved matter grant `proportionalRationScale S (∑_j dem_j) * dem_i`. -/
noncomputable def proportionalCellGrant {N : ℕ} (S : ℝ) (dem : Fin N → ℝ) (i : Fin N) : ℝ :=
  proportionalRationScale S (∑ j : Fin N, dem j) * dem i

/-- **Multi-Agent Conserved Rationing Law:** Simultaneous `N`-agent contention on cell stock `0 ≤ S`
with demands `0 ≤ dem_i` guarantees `0 ≤ S⁺`, `0 ≤ grant_i ≤ dem_i`, and exact total mass
conservation `S⁺ + ∑_i (carry_i + grant_i) = S + ∑_i carry_i`. -/
theorem proportionalCellRation_bounds_and_mass_conserved {N : ℕ}
    (S : ℝ) (dem carry : Fin N → ℝ)
    (hS : 0 ≤ S) (hd : ∀ i, 0 ≤ dem i) :
    let g := proportionalCellGrant S dem
    let S_next := S - ∑ i : Fin N, g i
    0 ≤ S_next ∧
      (∀ i : Fin N, 0 ≤ g i ∧ g i ≤ dem i) ∧
      S_next + ∑ i : Fin N, (carry i + g i) = S + ∑ i : Fin N, carry i := by
  intro g S_next
  have hmass : S_next + ∑ i : Fin N, (carry i + g i) = S + ∑ i : Fin N, carry i := by
    change (S - ∑ i : Fin N, g i) + ∑ i : Fin N, (carry i + g i) = S + ∑ i : Fin N, carry i
    rw [Finset.sum_add_distrib]
    ring
  by_cases hD : 0 < ∑ j : Fin N, dem j
  · have hscale : proportionalRationScale S (∑ j : Fin N, dem j) =
        min 1 (S / ∑ j : Fin N, dem j) := if_pos hD
    have hdiv_nonneg : 0 ≤ S / ∑ j : Fin N, dem j := div_nonneg hS (le_of_lt hD)
    have ha0 : 0 ≤ min (1 : ℝ) (S / ∑ j : Fin N, dem j) := le_min (by norm_num) hdiv_nonneg
    have ha1 : min (1 : ℝ) (S / ∑ j : Fin N, dem j) ≤ 1 := min_le_left _ _
    have haS : min (1 : ℝ) (S / ∑ j : Fin N, dem j) ≤ S / ∑ j : Fin N, dem j := min_le_right _ _
    have hsum_le : ∑ i : Fin N, g i ≤ S := by
      have hpull : ∑ i : Fin N, g i =
          min (1 : ℝ) (S / ∑ j : Fin N, dem j) * ∑ i : Fin N, dem i := by
        change ∑ i : Fin N, proportionalRationScale S (∑ j : Fin N, dem j) * dem i = _
        rw [hscale, ← Finset.mul_sum]
      rw [hpull]
      calc
        min (1 : ℝ) (S / ∑ j : Fin N, dem j) * ∑ i : Fin N, dem i
            ≤ (S / ∑ j : Fin N, dem j) * ∑ i : Fin N, dem i :=
          mul_le_mul_of_nonneg_right haS (le_of_lt hD)
        _ = S := div_mul_cancel₀ S (ne_of_gt hD)
    refine ⟨by change 0 ≤ S - ∑ i : Fin N, g i; linarith, fun i => ?_, hmass⟩
    change 0 ≤ proportionalRationScale S (∑ j : Fin N, dem j) * dem i ∧
      proportionalRationScale S (∑ j : Fin N, dem j) * dem i ≤ dem i
    rw [hscale]
    exact ⟨mul_nonneg ha0 (hd i), by linarith [mul_le_mul_of_nonneg_right ha1 (hd i)]⟩
  · have hscale : proportionalRationScale S (∑ j : Fin N, dem j) = 0 := if_neg hD
    have hgz : ∀ i : Fin N, g i = 0 := by
      intro i
      change proportionalRationScale S (∑ j : Fin N, dem j) * dem i = 0
      rw [hscale, zero_mul]
    have hsumz : ∑ i : Fin N, g i = 0 := Finset.sum_eq_zero (fun i _ => hgz i)
    refine ⟨by change 0 ≤ S - ∑ i : Fin N, g i; linarith, fun i => ?_, hmass⟩
    rw [hgz i]
    exact ⟨le_refl 0, hd i⟩

/-- **Agent-Order Symmetry (`0` Index-Priority Bias):** `proportionalCellGrant` commutes identically
with arbitrary `S_N` agent permutations. -/
theorem permVec_proportionalCellGrant_equivariant {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (S : ℝ) (dem : Fin N → ℝ) :
    permVec σ (proportionalCellGrant S dem) = proportionalCellGrant S (permVec σ dem) := by
  funext i
  unfold permVec proportionalCellGrant
  have hsum : (∑ j : Fin N, dem (σ.symm j)) = ∑ j : Fin N, dem j :=
    Equiv.sum_comp σ.symm dem
  rw [hsum]

end Physis.Developmental
