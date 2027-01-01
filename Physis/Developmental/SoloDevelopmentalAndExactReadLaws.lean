import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ReasoningParity
import Physis.Developmental.PrefrontalCraftAndCultureLaws

/-!
# Solo Developmental Psychology, Causal Sensorimotor Grounding & Exact-Read Starvation Laws (`C82`)

Machine-checked, `0 sorry` formalization of the six causal and developmental laws uncovered by
turning the white-box exact-read instrument (`recon == model`, `residual → 0`) onto `N = 1`
persistent solo organisms across Piagetian/Pavlovian/Tolman/Thorndike developmental paradigms
(`physis_dynamics/{portable_mind,solo_psych_exact_read}.py`):

1. **Simplex-Race Ingestive Starvation Wall & Gustatory Re-Afference Rescue (`S1`,
   `simplexRaceScore`, `simplexRace_starvation_wall`,
   `simplexRace_gustatory_rescue_witness`):**
   - In the `$S_K$`-symmetric motor race `π_i + eps_xi * ξ_i` (`ξ_i ∈ [0, 1]`), whenever an
     optic-flow locomotor or manipulative primitive `j` acquires `π_j > π_{i_eat} + eps_xi` while
     `i_eat` lacks sensory re-afference in `s_cont_fast`, `i_eat` loses the race for **every**
     noise vector `ξ ∈ [0, 1]^K` (`0` execution probability).
   - Routing gustatory/visceral re-afference (`pay_norm^2 + loss_norm^2`) into `s_cont_fast` so
     `π_{i_eat} + eps_xi > max_{j ≠ i_eat} π_j` restores strictly positive win witnesses (`ξ_{i_eat} = 1,
     ξ_{j ≠ i_eat} = 0`).

2. **Two-Stage Alpha-Synapse Causal Delay Selectivity (`S2`,
   `alphaSynapseDelay_zero_current_and_positive_causal_credit`,
   `permVec_alphaSynapseDelay_equivariant`):**
   - Under 1-tick world-to-sensor causal offset (`obs(T - 1)` arrives during Tick `T` while Tick `T`'s
     unexecuted exploratory draw enters `a_lat(T)` / `y_raw(T)`), a 1-stage leaky trace mixes
     positive credit (`dt * lam > 0`) onto Tick `T`'s unexecuted draw immediately, whereas the
     2-stage cascade `e_pre → e` assigns exact `0` instantaneous credit to a newly drawn action
     (`e_pre = 0 ⟹ e⁺ = 0`) while assigning strictly positive, `[-1, 1]`-bounded credit (`dt * lam > 0`)
     to Tick `T - 1`'s executed causal action (`e_pre = 1`), commuting (`0` residual) with `$S_K$`.

3. **Width-Invariant Overcomplete M1 Oja Gram Capacity Scaling (`S3`,
   `overcompleteOjaGramGain`, `overcompleteOjaGram_recruits_full_cortical_rank`):**
   - When `d_act ≥ K_raw > 0` (`24×6 → 48×12 → 96×24`), hardcoded Gram inhibition `8` caps total
     trace capacity at `K_raw / 8` (collapsing per-column mean squared norm `K_raw / (8 * d_act) → 0`),
     whereas width-invariant `overcompleteOjaGramGain K_raw d_act = 8 * K_raw / d_act ≤ 8` scales
     cortical capacity to `d_act / 8` (`1 / 8` per column across all `d_act` columns).

4. **Post-Prandial Meal Wake Guard (`S4`,
   `postPrandialMealSleepGate`,
   `postPrandialMealWakeGuard_unmutes_reward_and_preserves_dark_sleep`):**
   - Multiplying raw homeostatic sleep pressure `s_raw ∈ [0, 1]` by `reluVal (1 - 4 * pay_bus)`
     preserves `[0, 1]`, vanishes identically (`s_gate = 0`, `awake_mod = reluVal (1 - 8 * s_gate) = 1`)
     on every meal (`pay_bus ≥ 1 / 4`, preventing mid-bite glucose surges from muting hedonic
     reinforcement `F_val`), and equals `s_raw` identically (`100%` `_slow` sleep distillation
     preserved) in a dark food-free sleep harbor (`pay_bus = 0`).

5. **Symmetric Trace-TD First-Bite Bootstrap & Reversal Extinction (`S5`,
   `traceRewardGate`, `traceRewardObsErr`,
   `traceRewardGate_bootstraps_first_bite_and_extinguishes_reversal`):**
   - Gating second-order trace plasticity on `S_mem_1` by `clipVal 0 1 (4 * (pay_eff + nm_rew + loss_bus))`
     with signed error `clipVal (-1) 1 ((pay_eff + (1 / 2) * nm_rew) - pred_mem1)` ensures:
     (a) `0` unconfirmed drift in empty corridors (`pay_eff = nm_rew = loss_bus = 0`),
     (b) strictly positive visual-cue binding on the very first meal from `0` initialization
         (`pred_mem1 = 0, nm_rew = 0, pay_eff ≥ 1 / 4`, breaking the `no_primary_pay * nm_rew = 0`
         forward-cone bootstrap deadlock), and
     (c) strictly negative extinction on poisoned contingency reversal
         (`pay_eff = 0, nm_rew = 0, loss_bus ≥ 1 / 4, pred_mem1 > 0`).

6. **Bimanual Cross-Limb Oja Parasitism vs. Limb-Specific Grounding (`S6`,
   `bimanualCrossLimb_parasitism_vs_limbSpecific_clean`):**
   - Pooled bimanual outer plasticity `(e₁ + e₂) * (a₁ + a₂)` differs from clean limb-diagonal
     `e₁ * a₁ + e₂ * a₂` by `e₁ * a₂ + e₂ * a₁`, injecting non-zero parasitic drift `e₂ * a₁ ≠ 0`
     onto active primary locomotion column `a₁ ≠ 0` whenever idle secondary limb `e₂ ≠ 0` co-fires
     (`a₂ = 0`), whereas limb-specific `e₁ * a₁` eliminates cross-limb parasitism identically.
-/

namespace Physis.Developmental

/-! ## 1. Simplex-Race Ingestive Starvation Wall & Gustatory Re-Afference Rescue (`S1`) -/

/-- Noisy `$S_K$`-symmetric race score `π_i + eps_xi * ξ_i`. -/
def simplexRaceScore {K : ℕ} (pi xi : Fin K → ℝ) (eps_xi : ℝ) (i : Fin K) : ℝ :=
  pi i + eps_xi * xi i

/-- **Simplex-Race Ingestive Starvation Wall (`S1`):**
Whenever motor `j` exceeds `pi i_eat + eps_xi`, `i_eat` strictly loses the race against `j` for
every bounded noise vector `ξ ∈ [0, 1]^K` (`0` probability of ever executing `i_eat`). -/
theorem simplexRace_starvation_wall
    {K : ℕ} (pi xi : Fin K → ℝ) (eps_xi : ℝ) (i_eat j : Fin K)
    (hxi : ∀ k, 0 ≤ xi k ∧ xi k ≤ 1) (heps : 0 ≤ eps_xi)
    (hwall : pi i_eat + eps_xi < pi j) :
    simplexRaceScore pi xi eps_xi i_eat < simplexRaceScore pi xi eps_xi j := by
  unfold simplexRaceScore
  have h1 : eps_xi * xi i_eat ≤ eps_xi := by nlinarith [(hxi i_eat).2]
  have h2 : 0 ≤ eps_xi * xi j := mul_nonneg heps (hxi j).1
  linarith

/-- **Gustatory Re-Afference Rescue Witness (`S1` converse):**
Once gustatory/visceral re-afference lifts `pi i_eat + eps_xi > pi j` for all `j ≠ i_eat`, there
exists a valid `[0, 1]^K` noise realization under which `i_eat` strictly beats every competitor. -/
theorem simplexRace_gustatory_rescue_witness
    {K : ℕ} (pi : Fin K → ℝ) (eps_xi : ℝ) (i_eat : Fin K)
    (_heps : 0 ≤ eps_xi)
    (hrescue : ∀ j : Fin K, j ≠ i_eat → pi j < pi i_eat + eps_xi) :
    ∃ xi : Fin K → ℝ, (∀ k, 0 ≤ xi k ∧ xi k ≤ 1) ∧
      ∀ j : Fin K, j ≠ i_eat →
        simplexRaceScore pi xi eps_xi j < simplexRaceScore pi xi eps_xi i_eat := by
  refine ⟨fun k => if k = i_eat then 1 else 0, ?_, ?_⟩
  · intro k
    by_cases hk : k = i_eat <;> simp [hk]
  · intro j hj
    unfold simplexRaceScore
    simp [hj, hrescue j hj]

/-! ## 2. Two-Stage Alpha-Synapse Causal Delay Selectivity & `$S_K$` Equivariance (`S2`) -/

/-- **Two-Stage Alpha-Synapse Delay Selectivity (`S2`):**
At the start of Tick `T`, an unexecuted newly drawn action (`e_pre = 0, e = 0`) receives exact `0`
eligibility in Stage 2 (`leakyFieldStep dt lam 0 0 = 0`), whereas Tick `T - 1`'s executed causal
action (`e_pre = 1, e = 0`, drive `lam * 1`) receives strictly positive, `[-1, 1]`-bounded credit
`dt * lam > 0`. -/
theorem alphaSynapseDelay_zero_current_and_positive_causal_credit
    (dt lam : ℝ) (hdt : 0 < dt) (hlam : 0 < lam) (hcfl : dt * lam ≤ 1) :
    leakyFieldStep dt lam 0 0 = 0 ∧
      0 < leakyFieldStep dt lam 0 (lam * 1) ∧
      |leakyFieldStep dt lam 0 (lam * 1)| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leakyFieldStep; ring
  · unfold leakyFieldStep
    have hpos : 0 < dt * lam := mul_pos hdt hlam
    linarith
  · exact leakyFieldStep_mem_Icc dt lam 1 0 (lam * 1) (le_of_lt hdt) (le_of_lt hlam) hcfl
      (by norm_num) (by rw [abs_of_pos (by linarith)])

/-- **Port-Blind `$S_K$` Equivariance of Two-Stage Alpha-Synapse Cascade (`D4`):** -/
theorem permVec_alphaSynapseDelay_equivariant
    {K : ℕ} (σ : Equiv.Perm (Fin K)) (dt lam1 lam2 : ℝ)
    (e_pre e u : Fin K → ℝ) :
    (fun i => leakyFieldStep dt lam2 (permVec σ e i)
      (lam2 * leakyFieldStep dt lam1 (permVec σ e_pre i) (lam1 * permVec σ u i))) =
    permVec σ (fun i => leakyFieldStep dt lam2 (e i)
      (lam2 * leakyFieldStep dt lam1 (e_pre i) (lam1 * u i))) := by
  funext i
  unfold permVec leakyFieldStep
  rfl

/-! ## 3. Width-Invariant Overcomplete M1 Oja Gram Capacity Scaling (`S3`) -/

/-- Width-invariant overcomplete M1 Oja Gram inhibition coefficient `8 * K_raw / d_act`. -/
noncomputable def overcompleteOjaGramGain (K_raw d_act : ℝ) : ℝ :=
  8 * K_raw / d_act

/-- **Overcomplete M1 Oja Capacity Scaling Law (`S3`):**
For `0 < K_raw ≤ d_act`, `overcompleteOjaGramGain K_raw d_act ∈ (0, 8]` and scales total trace
capacity `K_raw / c_oja` to `d_act / 8` (`1 / 8` equilibrium squared norm per cortical column),
whereas fixed Gram gain `8` shrinks per-column mean capacity `K_raw / (8 * d_act) ≤ 1 / 8`
(strictly `< 1 / 8` whenever `K_raw < d_act`). -/
theorem overcompleteOjaGram_recruits_full_cortical_rank
    (K_raw d_act : ℝ) (hK : 0 < K_raw) (hd : K_raw ≤ d_act) :
    0 < overcompleteOjaGramGain K_raw d_act ∧
      overcompleteOjaGramGain K_raw d_act ≤ 8 ∧
      K_raw / overcompleteOjaGramGain K_raw d_act = d_act / 8 ∧
      (K_raw < d_act → K_raw / (8 * d_act) < 1 / 8) := by
  unfold overcompleteOjaGramGain
  have hd_pos : 0 < d_act := lt_of_lt_of_le hK hd
  refine ⟨div_pos (by linarith) hd_pos, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hd_pos]; linarith
  · have hK_ne : K_raw ≠ 0 := ne_of_gt hK
    have hd_ne : d_act ≠ 0 := ne_of_gt hd_pos
    field_simp [hK_ne, hd_ne]
  · intro hlt
    have hden : 0 < 8 * d_act := by linarith
    rw [div_lt_div_iff₀ hden (by norm_num)]
    linarith

/-! ## 4. Post-Prandial Meal Wake Guard (`S4`) -/

/-- Post-prandial meal-guarded sleep consolidation gate. -/
def postPrandialMealSleepGate (s_raw pay_bus : ℝ) : ℝ :=
  clipVal 0 1 (s_raw * reluVal (1 - 4 * pay_bus))

/-- **Post-Prandial Meal Wake Guard Law (`S4`):**
For `s_raw ∈ [0, 1]`:
1. `postPrandialMealSleepGate s_raw pay_bus ∈ [0, 1]`;
2. In a food-free dark sleep harbor (`pay_bus = 0`), `postPrandialMealSleepGate s_raw 0 = s_raw`
   (`100%` `_slow` sleep distillation preserved);
3. During any active meal (`1 / 4 ≤ pay_bus`), `postPrandialMealSleepGate s_raw pay_bus = 0` and
   `awake_mod = reluVal (1 - 8 * s_gate) = 1` (`0` post-prandial reward muting). -/
theorem postPrandialMealWakeGuard_unmutes_reward_and_preserves_dark_sleep
    (s_raw pay_bus : ℝ) (hs0 : 0 ≤ s_raw) (hs1 : s_raw ≤ 1) :
    (0 ≤ postPrandialMealSleepGate s_raw pay_bus ∧ postPrandialMealSleepGate s_raw pay_bus ≤ 1) ∧
      (pay_bus = 0 → postPrandialMealSleepGate s_raw pay_bus = s_raw) ∧
      ((1 : ℝ) / 4 ≤ pay_bus →
        postPrandialMealSleepGate s_raw pay_bus = 0 ∧
        reluVal (1 - 8 * postPrandialMealSleepGate s_raw pay_bus) = 1) := by
  refine ⟨clipVal_mem_Icc 0 1 _ (by norm_num), ?_, ?_⟩
  · intro hp0
    subst hp0
    unfold postPrandialMealSleepGate reluVal clipVal
    have h1 : max (1 - 4 * (0 : ℝ)) 0 = 1 := by norm_num
    rw [h1, mul_one, max_eq_left hs0, min_eq_left hs1]
  · intro hp
    have hg0 : postPrandialMealSleepGate s_raw pay_bus = 0 := by
      unfold postPrandialMealSleepGate reluVal clipVal
      have hle : 1 - 4 * pay_bus ≤ 0 := by linarith
      rw [max_eq_right hle, mul_zero]
      norm_num
    refine ⟨hg0, ?_⟩
    rw [hg0]
    unfold reluVal
    norm_num

/-! ## 5. Symmetric Trace-TD First-Bite Bootstrap & Reversal Extinction (`S5`) -/

/-- Symmetric primary-meal + secondary-onset + toxic-reversal trace gate on `S_mem_1`. -/
def traceRewardGate (pay_eff nm_rew loss_bus : ℝ) : ℝ :=
  clipVal 0 1 (4 * (pay_eff + nm_rew + loss_bus))

/-- Signed contractive (`alpha = 1/2 < 1`) trace reward prediction error on `S_mem_1`. -/
noncomputable def traceRewardObsErr (pay_eff nm_rew pred_mem1 : ℝ) : ℝ :=
  clipVal (-1) 1 ((pay_eff + (1 / 2) * nm_rew) - pred_mem1)

/-- **Trace-TD First-Bite Bootstrap & Contingency-Reversal Extinction Law (`S5`):**
1. Empty corridor neutrality: `pay_eff = nm_rew = loss_bus = 0 ⟹ gate * err = 0`;
2. First-bite bootstrap from zero weights: `1 / 4 ≤ pay_eff ≤ 1, nm_rew = 0, loss_bus = 0,
   pred_mem1 = 0 ⟹ 0 < gate * err` (whereas `no_primary_pay * nm_rew = 0` deadlocks at `0`);
3. Contingency-reversal extinction: `pay_eff = 0, nm_rew = 0, 1 / 4 ≤ loss_bus, 0 < pred_mem1 ⟹
   gate * err < 0` (actively extinguishing stale visual reward weights on poisoned reversal). -/
theorem traceRewardGate_bootstraps_first_bite_and_extinguishes_reversal
    (pay_eff nm_rew loss_bus pred_mem1 : ℝ) :
    (pay_eff = 0 ∧ nm_rew = 0 ∧ loss_bus = 0 →
      traceRewardGate pay_eff nm_rew loss_bus *
        traceRewardObsErr pay_eff nm_rew pred_mem1 = 0) ∧
    ((1 : ℝ) / 4 ≤ pay_eff ∧ pay_eff ≤ 1 ∧ nm_rew = 0 ∧ loss_bus = 0 ∧ pred_mem1 = 0 →
      0 < traceRewardGate pay_eff nm_rew loss_bus *
        traceRewardObsErr pay_eff nm_rew pred_mem1) ∧
    (pay_eff = 0 ∧ nm_rew = 0 ∧ (1 : ℝ) / 4 ≤ loss_bus ∧ 0 < pred_mem1 →
      traceRewardGate pay_eff nm_rew loss_bus *
        traceRewardObsErr pay_eff nm_rew pred_mem1 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hp, hn, hl⟩
    subst hp; subst hn; subst hl
    unfold traceRewardGate clipVal
    norm_num
  · rintro ⟨hp1, hp2, hn, hl, hpr⟩
    subst hn; subst hl; subst hpr
    unfold traceRewardGate traceRewardObsErr clipVal
    have hg : min (max (4 * (pay_eff + 0 + 0)) 0) 1 = 1 := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have he : min (max (pay_eff + 1 / 2 * 0 - 0) (-1)) 1 = pay_eff := by
      have h_simp : pay_eff + 1 / 2 * 0 - 0 = pay_eff := by ring
      rw [h_simp, max_eq_left (by linarith), min_eq_left hp2]
    rw [hg, he]
    linarith
  · rintro ⟨hp, hn, hl, hpr⟩
    subst hp; subst hn
    unfold traceRewardGate traceRewardObsErr clipVal
    have hg : min (max (4 * (0 + 0 + loss_bus)) 0) 1 = 1 := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have hneg : 0 + 1 / 2 * 0 - pred_mem1 < 0 := by linarith
    have he_neg : min (max (0 + 1 / 2 * 0 - pred_mem1) (-1)) 1 < 0 := by
      by_cases hlt : 0 + 1 / 2 * 0 - pred_mem1 ≤ -1
      · rw [max_eq_right hlt, min_eq_left (by norm_num)]; norm_num
      · rw [max_eq_left (le_of_not_ge hlt), min_eq_left (by linarith)]; exact hneg
    rw [hg, one_mul]
    exact he_neg

/-! ## 6. Bimanual Cross-Limb Oja Parasitism vs. Limb-Specific Grounding (`S6`) -/

/-- **Bimanual Cross-Limb Oja Parasitism Elimination (`S6`):**
Pooled bimanual outer plasticity `(e₁ + e₂) * (a₁ + a₂)` differs from limb-diagonal
`e₁ * a₁ + e₂ * a₂` by `e₁ * a₂ + e₂ * a₁`, injecting non-zero parasitic drift `e₂ * a₁ ≠ 0`
onto primary column `a₁ ≠ 0` whenever idle secondary limb `e₂ ≠ 0` co-fires (`a₂ = 0`), whereas
limb-specific `e₁ * a₁` has zero cross-limb error. -/
theorem bimanualCrossLimb_parasitism_vs_limbSpecific_clean
    (e1 e2 a1 a2 : ℝ) :
    (e1 + e2) * (a1 + a2) - (e1 * a1 + e2 * a2) = e1 * a2 + e2 * a1 ∧
      (a2 = 0 ∧ e2 ≠ 0 ∧ a1 ≠ 0 → (e1 + e2) * (a1 + a2) - e1 * a1 ≠ 0) := by
  refine ⟨by ring, ?_⟩
  rintro ⟨ha2, he2, ha1⟩
  subst ha2
  have hrew : (e1 + e2) * (a1 + 0) - e1 * a1 = e2 * a1 := by ring
  rw [hrew]
  exact mul_ne_zero he2 ha1

/-! ## 7. `$S_D$`-Equivariant Foveal Foreground-vs-Background Glare Unmixing (`S7`) -/

/-- Port-blind `$S_D$`-equivariant spatial mean-centered retinal contrast `v_i - (1 / D) * ∑_j v_j`. -/
noncomputable def spatialMeanCenter {D : ℕ} (v : Fin D → ℝ) (i : Fin D) : ℝ :=
  v i - (∑ j : Fin D, v j) / (D : ℝ)

/-- **Ambient Room-Glare Annihilation & Foreground Pop-Out Isolation (`S7`):**
Adding any uniform room background glare `c` across all `D > 0` visual rays cancels identically
from `spatialMeanCenter`, leaving pure foreground target contrast `spatialMeanCenter f`
(and exact `0` in an empty uniform room). -/
theorem spatialMeanCenter_annihilates_room_glare_and_isolates_foreground
    {D : ℕ} (hD : 0 < D) (c : ℝ) (f : Fin D → ℝ) (i : Fin D) :
    spatialMeanCenter (fun j => c + f j) i = spatialMeanCenter f i ∧
      spatialMeanCenter (fun _ : Fin D => c) i = 0 := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  refine ⟨?_, ?_⟩
  · unfold spatialMeanCenter
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hD_ne]
    ring
  · unfold spatialMeanCenter
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hD_ne]
    ring

/-- **Port-Blind `$S_D$` Wire-Permutation Equivariance of Spatial Mean-Centering (`D4`):** -/
theorem permVec_spatialMeanCenter_equivariant
    {D : ℕ} (σ : Equiv.Perm (Fin D)) (v : Fin D → ℝ) :
    spatialMeanCenter (permVec σ v) = permVec σ (spatialMeanCenter v) := by
  funext i
  unfold spatialMeanCenter permVec
  have hsum : (∑ j : Fin D, v (σ.symm j)) = ∑ j : Fin D, v j :=
    Fintype.sum_equiv σ.symm (fun j => v (σ.symm j)) v (fun _ => rfl)
  rw [hsum]

/-! ## 8. Symmetric Bistable Context-Page Switch & Non-Destructive Policy Routing (`S8`) -/

/-- Smooth `D1`-Lipschitz bistable context-page target on `[0, 1]`:
holds Page 0 (`s = 0`) and Page 1 (`s = 1`) stationary when `err = 0`, and toggles between
pages whenever unrewarded habit frustration or acute toxin error `err` crosses threshold. -/
noncomputable def bistableContextSwitchTarget (s err : ℝ) : ℝ :=
  clipVal 0 1 (s + 4 * err * (1 - 2 * s) + (1 / 2) * s * (2 * s - 1))

/-- **Symmetric Bistable Context-Page Holding & Bidirectional Regime Flip Law (`S8`):**
1. `bistableContextSwitchTarget s err ∈ [0, 1]`;
2. Page 0 (`s = 0`, `0` birth perturbation) and Page 1 (`s = 1`) are both exact fixed points at `err = 0`;
3. Frustration `err ≥ 1 / 4` in Page 0 flips target strictly above `1 / 2` (to `1`);
4. Frustration `err ≥ 3 / 8` in Page 1 flips target strictly below `1 / 2` (back to `0`). -/
theorem bistableContextSwitch_mem_Icc_and_holds_both_pages_and_flips
    (s err : ℝ) :
    (0 ≤ bistableContextSwitchTarget s err ∧ bistableContextSwitchTarget s err ≤ 1) ∧
      bistableContextSwitchTarget 0 0 = 0 ∧
      bistableContextSwitchTarget 1 0 = 1 ∧
      ((1 : ℝ) / 4 ≤ err → (1 : ℝ) / 2 < bistableContextSwitchTarget 0 err) ∧
      ((3 : ℝ) / 8 ≤ err → bistableContextSwitchTarget 1 err < (1 : ℝ) / 2) := by
  refine ⟨clipVal_mem_Icc 0 1 _ (by norm_num), ?_, ?_, ?_, ?_⟩
  · unfold bistableContextSwitchTarget clipVal; norm_num
  · unfold bistableContextSwitchTarget clipVal; norm_num
  · intro herr
    unfold bistableContextSwitchTarget clipVal
    have hinner : (1 : ℝ) ≤ 0 + 4 * err * (1 - 2 * 0) + 1 / 2 * 0 * (2 * 0 - 1) := by linarith
    have hmax : 1 ≤ max (0 + 4 * err * (1 - 2 * 0) + 1 / 2 * 0 * (2 * 0 - 1)) 0 :=
      le_trans hinner (le_max_left _ _)
    rw [min_eq_right hmax]
    norm_num
  · intro herr
    unfold bistableContextSwitchTarget clipVal
    have hinner : 1 + 4 * err * (1 - 2 * 1) + 1 / 2 * 1 * (2 * 1 - 1) ≤ 0 := by linarith
    rw [max_eq_right hinner]
    norm_num

/-- **Non-Destructive Context-Switched Policy Readout (`S8`):**
Interpolating `(1 - H_switch) * W_pol_slow + H_switch * W_pol_sw_tot` executes Page 0 at `H_switch = 0`
and executes Page 1 at `H_switch = 1` without erasing `W_pol_slow`. -/
theorem contextSwitchedPolicy_preserves_page0_while_executing_page1
    (w_page0 w_page1 : ℝ) :
    (1 - (0 : ℝ)) * w_page0 + (0 : ℝ) * w_page1 = w_page0 ∧
      (1 - (1 : ℝ)) * w_page0 + (1 : ℝ) * w_page1 = w_page1 := by
  constructor <;> ring

/-- **`$S_A$`-Invariance of `amax`-Free Expected Perseverative Habituation (`D1` / `D4`):** -/
theorem permVec_perseverativeHabitExpectation_invariant
    {A : ℕ} (σ : Equiv.Perm (Fin A)) (r_hab pi_act : Fin A → ℝ) :
    (∑ i : Fin A, permVec σ r_hab i * permVec σ pi_act i) =
      ∑ i : Fin A, r_hab i * pi_act i :=
  Fintype.sum_equiv σ.symm
    (fun x => permVec σ r_hab x * permVec σ pi_act x)
    (fun x => r_hab x * pi_act x)
    (fun _ => rfl)

/-! ## 9. Single-Matrix Continuous Outcome-Contingency Subspace Steering (`S9`) -/

/-- Continuous `$S_L$`-equivariant outcome-contingency target `clipVal (-1) 1 (4 * f * s_i)`:
projects signed hedonic/frustration outcome `f` onto episodic sensory-action trace `s` inside
the shared `L`-dimensional cortical space (`0` duplicate policy sheets). -/
noncomputable def outcomeContingencyTarget {L : ℕ} (f : ℝ) (s : Fin L → ℝ) (i : Fin L) : ℝ :=
  clipVal (-1) 1 (4 * f * s i)

/-- **Single-Matrix Antipodal Contingency Flip & Shared-Skill Preservation (`S9`):**
Inside a single shared policy matrix `W : Fin A → Fin L → ℝ`, flipping the continuous outcome-contingency
vector from `+u_A` to `-u_A` upon negative outcome reverses the contingency action drive
`-(∑_j W_{a,j} u_{A,j})` without erasing `W`, while keeping the shared sensorimotor skill drive
`∑_j W_{a,j} x_skill_j` completely intact (`0` blank-page amnesia). -/
theorem singleMatrixContingencyFlip_reverses_action_and_preserves_orthogonal_skills
    {A L : ℕ} (W : Fin A → Fin L → ℝ) (x_skill u_A : Fin L → ℝ) (a : Fin A) :
    (∑ j : Fin L, W a j * (x_skill j - u_A j)) - (∑ j : Fin L, W a j * x_skill j) =
      -(∑ j : Fin L, W a j * u_A j) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Single-Matrix Orthogonal Superposition & Zero-Update `A → B → A` Return Recovery (`S9`):**
When shared skill cue `x_skill` and contingency vectors `u_A, u_B` are mutually orthogonal in `ℝ^L`
(`‖u_A‖₂² = ‖u_B‖₂² = 1`), **one** consolidated policy row `g_A * u_A - g_B * u_B` (and skill row `g_s * x_skill`):
1. Outputs `+g_A` in Regime A (`x_skill + u_A`),
2. Outputs `-g_B` in Regime B (`x_skill + u_B`),
3. Preserves identical shared-skill execution across both regimes, and
4. Recovers `+g_A` immediately upon `A → B → A` return to `x_skill + u_A` with `0` weight updates. -/
theorem singleMatrixSuperposition_holds_both_contingencies_and_recovers_return
    {L : ℕ} (x_skill u_A u_B : Fin L → ℝ) (g_s g_A g_B : ℝ)
    (hSA : ∑ j : Fin L, x_skill j * u_A j = 0)
    (hSB : ∑ j : Fin L, x_skill j * u_B j = 0)
    (hAB : ∑ j : Fin L, u_A j * u_B j = 0)
    (hAA : ∑ j : Fin L, u_A j * u_A j = 1)
    (hBB : ∑ j : Fin L, u_B j * u_B j = 1) :
    (∑ j : Fin L, (g_A * u_A j - g_B * u_B j) * (x_skill j + u_A j) = g_A) ∧
      (∑ j : Fin L, (g_A * u_A j - g_B * u_B j) * (x_skill j + u_B j) = -g_B) ∧
      (∑ j : Fin L, (g_s * x_skill j) * (x_skill j + u_A j) =
        ∑ j : Fin L, (g_s * x_skill j) * (x_skill j + u_B j)) := by
  have hAS : ∑ j : Fin L, u_A j * x_skill j = 0 := by
    rw [← hSA]; apply Finset.sum_congr rfl; intro j _; ring
  have hBS : ∑ j : Fin L, u_B j * x_skill j = 0 := by
    rw [← hSB]; apply Finset.sum_congr rfl; intro j _; ring
  have hBA : ∑ j : Fin L, u_B j * u_A j = 0 := by
    rw [← hAB]; apply Finset.sum_congr rfl; intro j _; ring
  refine ⟨?_, ?_, ?_⟩
  · have hexp :
        (∑ j : Fin L, (g_A * u_A j - g_B * u_B j) * (x_skill j + u_A j)) =
          g_A * (∑ j : Fin L, u_A j * x_skill j) + g_A * (∑ j : Fin L, u_A j * u_A j) -
            g_B * (∑ j : Fin L, u_B j * x_skill j) - g_B * (∑ j : Fin L, u_B j * u_A j) := by
      simp only [ Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib ]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hexp, hAS, hAA, hBS, hBA]; ring
  · have hexp :
        (∑ j : Fin L, (g_A * u_A j - g_B * u_B j) * (x_skill j + u_B j)) =
          g_A * (∑ j : Fin L, u_A j * x_skill j) + g_A * (∑ j : Fin L, u_A j * u_B j) -
            g_B * (∑ j : Fin L, u_B j * x_skill j) - g_B * (∑ j : Fin L, u_B j * u_B j) := by
      simp only [ Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib ]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hexp, hAS, hAB, hBS, hBB]; ring
  · have hexp1 :
        (∑ j : Fin L, (g_s * x_skill j) * (x_skill j + u_A j)) =
          g_s * (∑ j : Fin L, x_skill j * x_skill j) + g_s * (∑ j : Fin L, x_skill j * u_A j) := by
      simp only [ Finset.mul_sum, ← Finset.sum_add_distrib ]
      apply Finset.sum_congr rfl; intro j _; ring
    have hexp2 :
        (∑ j : Fin L, (g_s * x_skill j) * (x_skill j + u_B j)) =
          g_s * (∑ j : Fin L, x_skill j * x_skill j) + g_s * (∑ j : Fin L, x_skill j * u_B j) := by
      simp only [ Finset.mul_sum, ← Finset.sum_add_distrib ]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hexp1, hexp2, hSA, hSB]

/-- **Port-Blind `$S_L$` Equivariance of `outcomeContingencyTarget` (`D4`):** -/
theorem permVec_outcomeContingencyTarget_equivariant
    {L : ℕ} (σ : Equiv.Perm (Fin L)) (f : ℝ) (s : Fin L → ℝ) :
    permVec σ (outcomeContingencyTarget f s) = outcomeContingencyTarget f (permVec σ s) := by
  funext i
  rfl

/-! ## 10. Appetitive Salience Object-Permanence Working-Memory Persistence (`S10`) -/

/-- Appetitive incentive-salience write gate `clipVal 0 1 (8 * reluVal (reluVal (v_rew - v_pain) - 1 / 16))`:
latches visible rewarding goals into working memory before detour turns even when `D_orient = 0`,
and freezes at `0` (`0.0` memory drift) when the goal rotates out of the forward visual cone. -/
noncomputable def appetitiveSalienceGate (v_rew v_pain : ℝ) : ℝ :=
  clipVal 0 1 (8 * reluVal (reluVal (v_rew - v_pain) - 1 / 16))

/-- **Piagetian Object-Permanence Capture & Zero-Drift Occlusion Hold (`S10`):**
1. Any visible net-rewarding goal `v_rew > v_pain + 1 / 16` opens `appetitiveSalienceGate v_rew v_pain > 0`
   even at zero surprise (`D_orient = 0, F_val = 0`);
2. During blind `90°` sidestep detour occlusion (`v_rew = 0, v_pain = 0, pay = 0`),
   `appetitiveSalienceGate 0 0 = 0`, and `gatedWMRegisterStep` holds the pre-occlusion goal `wm_val`
   with exact `0` drift (`wm_val' = wm_val`). -/
theorem objectPermanenceSalience_captures_goal_and_holds_under_occlusion
    (α v_rew v_pain wm_val x_goal : ℝ) (hrew : v_pain + 1 / 16 < v_rew) :
    0 < appetitiveSalienceGate v_rew v_pain ∧
      appetitiveSalienceGate 0 0 = 0 ∧
      gatedWMRegisterStep wm_val x_goal α (appetitiveSalienceGate 0 0) 0 = wm_val := by
  have hdiff : (1 : ℝ) / 16 < v_rew - v_pain := by linarith
  have hrel1 : reluVal (v_rew - v_pain) = v_rew - v_pain := by
    unfold reluVal; exact max_eq_left (by linarith)
  have hpos2 : 0 < (v_rew - v_pain) - 1 / 16 := by linarith
  have hrel2 : reluVal ((v_rew - v_pain) - 1 / 16) = (v_rew - v_pain) - 1 / 16 := by
    unfold reluVal; exact max_eq_left (le_of_lt hpos2)
  have hg0 : appetitiveSalienceGate 0 0 = 0 := by
    unfold appetitiveSalienceGate clipVal reluVal
    norm_num
  refine ⟨?_, hg0, ?_⟩
  · unfold appetitiveSalienceGate clipVal
    rw [hrel1, hrel2]
    have h8 : 0 < 8 * ((v_rew - v_pain) - 1 / 16) := by linarith
    have hmax : 0 < max (8 * ((v_rew - v_pain) - 1 / 16)) 0 :=
      lt_of_lt_of_le h8 (le_max_left _ _)
    exact lt_min hmax (by norm_num)
  · rw [hg0]
    unfold gatedWMRegisterStep
    norm_num

/-! ## 11. Activity-Tagged Sleep Consolidation (`S11`: Synaptic Tag-and-Capture) -/

/-- **Activity-Tagged Sleep Consolidation Protects Untagged Skills & Distills Tagged Skills (`S11`):**
1. On an untagged action/effector row (`tag = 0`, e.g., locomotion during a stationary tasting or anvil session
   where `w_fast = 0`), `sleepDistillStep dt lam_slow w_slow (s_gate * 0) 0 = w_slow` (`0` overnight dilution);
2. On an actively tagged row (`0 < tag_act ≤ 1`) during sated sleep (`0 < s_gate ≤ 1`), `w_slow` strictly
   contracts toward `w_fast` whenever `w_slow ≠ w_fast` while remaining inside `[-B, B]`. -/
theorem activityTaggedSleepDistill_protects_untagged_and_distills_tagged
    (dt lam_slow B w_slow s_gate tag_act w_fast : ℝ)
    (hdt : 0 < dt) (hlam : 0 < lam_slow) (hstab : dt * lam_slow ≤ 1)
    (hsg0 : 0 < s_gate) (hsg1 : s_gate ≤ 1)
    (htag0 : 0 < tag_act) (htag1 : tag_act ≤ 1)
    (hs : -B ≤ w_slow ∧ w_slow ≤ B) (hf : -B ≤ w_fast ∧ w_fast ≤ B)
    (hneq : w_slow ≠ w_fast) :
    sleepDistillStep dt lam_slow w_slow (s_gate * 0) 0 = w_slow ∧
      |sleepDistillStep dt lam_slow w_slow (s_gate * tag_act) w_fast - w_fast| < |w_slow - w_fast| ∧
      (-B ≤ sleepDistillStep dt lam_slow w_slow (s_gate * tag_act) w_fast ∧
        sleepDistillStep dt lam_slow w_slow (s_gate * tag_act) w_fast ≤ B) := by
  have hunt : sleepDistillStep dt lam_slow w_slow (s_gate * 0) 0 = w_slow := by
    rw [mul_zero]
    exact sleepDistillStep_awake_frozen dt lam_slow w_slow 0
  set g : ℝ := s_gate * tag_act
  have hg_pos : 0 < g := mul_pos hsg0 htag0
  have hg_le1 : g ≤ 1 := by
    dsimp [g]
    calc
      s_gate * tag_act ≤ s_gate * 1 := mul_le_mul_of_nonneg_left htag1 (le_of_lt hsg0)
      _ = s_gate := mul_one _
      _ ≤ 1 := hsg1
  have hα_pos : 0 < dt * lam_slow * g := mul_pos (mul_pos hdt hlam) hg_pos
  have hα_le1 : dt * lam_slow * g ≤ 1 := by
    calc
      dt * lam_slow * g ≤ dt * lam_slow * 1 :=
        mul_le_mul_of_nonneg_left hg_le1 (le_of_lt (mul_pos hdt hlam))
      _ = dt * lam_slow := mul_one _
      _ ≤ 1 := hstab
  have hcontr := sleepDistillStep_contracts_to_fast dt lam_slow w_slow g w_fast hα_le1
  have hdist_pos : 0 < |w_slow - w_fast| := abs_pos.mpr (sub_ne_zero.mpr hneq)
  refine ⟨hunt, ?_, ?_⟩
  · rw [hcontr]
    nlinarith
  · exact sleepDistillStep_mem_Icc dt lam_slow B w_slow g w_fast
      (le_of_lt hdt) (le_of_lt hlam) hstab (le_of_lt hg_pos) hg_le1 hs hf

/-- **Port-Blind `S_M × S_N` Equivariance of Row-Tagged Matrix Sleep Distillation (`D4`, `S11`):** -/
theorem permMat_taggedSleepDistill_equivariant
    {M N : ℕ} (σr : Equiv.Perm (Fin M)) (σc : Equiv.Perm (Fin N))
    (dt lam_slow s_gate : ℝ) (tag : Fin M → ℝ) (W_slow W_fast : Fin M → Fin N → ℝ) :
    (fun i j =>
      sleepDistillStep dt lam_slow (permMat σr σc W_slow i j)
        (s_gate * permVec σr tag i) (permMat σr σc W_fast i j)) =
      permMat σr σc (fun i j => sleepDistillStep dt lam_slow (W_slow i j) (s_gate * tag i) (W_fast i j)) := by
  funext i j
  rfl

/-! ## 12. Egocentric Self-Motion Working-Memory Goal Rotation (`S12`) -/

/-- Egocentric bilinear action-rotated working-memory goal candidate
`clipVal (-1) 1 (w_i + factoredBilinearForward Ws Wa Wout w a i)`. -/
noncomputable def egocentricGoalCandidate {R d da : ℕ}
    (Ws : Fin R → Fin d → ℝ) (Wa : Fin R → Fin da → ℝ) (Wout : Fin d → Fin R → ℝ)
    (w : Fin d → ℝ) (a : Fin da → ℝ) (i : Fin d) : ℝ :=
  clipVal (-1) 1 (w i + factoredBilinearForward Ws Wa Wout w a i)

/-- **Egocentric Bilinear Working-Memory Rotation Under Occluded Self-Motion & Zero-Drift Rest Hold (`S12`):**
1. At rest or in dark stillness (`g_rot = 0`), `gatedWMRegisterStep` holds `w i` with exact `0` drift;
2. Under active occluded turning/locomotion (`g_rot = 1, 0 < α`) with non-zero bilinear transition
   `factoredBilinearForward Ws Wa Wout w a i ≠ 0` inside `[-1, 1]`, `gatedWMRegisterStep` strictly
   rotates the held working-memory goal coordinate (`w' i ≠ w i`). -/
theorem egocentricBilinearWMRotation_updates_under_motion_and_holds_at_rest
    {R d da : ℕ} (Ws : Fin R → Fin d → ℝ) (Wa : Fin R → Fin da → ℝ) (Wout : Fin d → Fin R → ℝ)
    (w : Fin d → ℝ) (a : Fin da → ℝ) (α : ℝ) (i : Fin d)
    (hα : 0 < α)
    (hin : -1 ≤ w i + factoredBilinearForward Ws Wa Wout w a i ∧
      w i + factoredBilinearForward Ws Wa Wout w a i ≤ 1)
    (hrot : factoredBilinearForward Ws Wa Wout w a i ≠ 0) :
    gatedWMRegisterStep (w i) (egocentricGoalCandidate Ws Wa Wout w a i) α 0 0 = w i ∧
      gatedWMRegisterStep (w i) (egocentricGoalCandidate Ws Wa Wout w a i) α 1 0 ≠ w i := by
  refine ⟨?_, ?_⟩
  · unfold gatedWMRegisterStep
    norm_num
  · have hclip :
        egocentricGoalCandidate Ws Wa Wout w a i =
          w i + factoredBilinearForward Ws Wa Wout w a i := by
      unfold egocentricGoalCandidate clipVal
      rw [max_eq_left hin.1, min_eq_left hin.2]
    unfold gatedWMRegisterStep
    rw [hclip]
    have hmin1 : min (1 : ℝ) (1 + 0) = 1 := by norm_num
    rw [hmin1]
    intro heq
    have hmul0 : α * factoredBilinearForward Ws Wa Wout w a i = 0 := by linarith
    exact (mul_ne_zero (ne_of_gt hα) hrot) hmul0

/-! ## 13. Tolman Latent Cognitive-Map Homing Under Appetitive Deliberation (`S13`) -/

/-- Appetitive + serotonergic deliberation gate `clipVal 0 1 (nm_5ht + (1 / 2) * V_hunger)`:
stays `0` when sated and safe (`nm_5ht = 0, V_hunger = 0`) and opens `> 0` under hunger (`V_hunger > 0`)
so backward cognitive-map preimages `W_rel^T w_rew` latch into working memory & SAT deliberation. -/
noncomputable def appetitiveDelibGate (nm_5ht V_hunger : ℝ) : ℝ :=
  clipVal 0 1 (nm_5ht + (1 / 2) * V_hunger)

/-- **Tolman Latent Cognitive-Map Backward Preimage Homing (`S13`):**
Given an unrewarded `1`-hop spatial transition `W_rel` learned while sated (`W_rel goal door_true > 0`,
`W_rel goal door_foil = 0`) and terminal reward `w_rew` learned directly at `goal` (`w_rew goal > 0`,
`0` elsewhere):
1. When sated and safe (`nm_5ht = 0, V_hunger = 0`), `appetitiveDelibGate 0 0 = 0`;
2. When hungry (`0 < V_hunger`), `0 < appetitiveDelibGate 0 V_hunger` and the backward preimage
   `(W_rel^T w_rew)` strictly separates `door_true` over `door_foil` (`0 = g_foil < g_true`). -/
theorem tolmanBackwardPreimage_homing_under_appetitive_delib
    {L : ℕ} (W_rel : Fin L → Fin L → ℝ) (w_rew : Fin L → ℝ)
    (goal door_true door_foil : Fin L) (V_hunger : ℝ)
    (hV : 0 < V_hunger)
    (hrew_pos : 0 < w_rew goal)
    (hrew_supp : ∀ j : Fin L, j ≠ goal → w_rew j = 0)
    (hlink_true : 0 < W_rel goal door_true)
    (hlink_foil : W_rel goal door_foil = 0) :
    appetitiveDelibGate 0 0 = 0 ∧
      0 < appetitiveDelibGate 0 V_hunger ∧
      (∑ j : Fin L, W_rel j door_foil * w_rew j) < (∑ j : Fin L, W_rel j door_true * w_rew j) := by
  have hg0 : appetitiveDelibGate 0 0 = 0 := by
    unfold appetitiveDelibGate clipVal
    norm_num
  have hgpos : 0 < appetitiveDelibGate 0 V_hunger := by
    unfold appetitiveDelibGate clipVal
    have h1 : 0 < (0 : ℝ) + (1 / 2) * V_hunger := by linarith
    exact lt_min (lt_of_lt_of_le h1 (le_max_left _ _)) (by norm_num)
  have hsum_foil : (∑ j : Fin L, W_rel j door_foil * w_rew j) = 0 := by
    rw [Finset.sum_eq_single goal]
    · rw [hlink_foil, zero_mul]
    · intro j _ hj
      rw [hrew_supp j hj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ goal))
  have hsum_true : (∑ j : Fin L, W_rel j door_true * w_rew j) = W_rel goal door_true * w_rew goal := by
    rw [Finset.sum_eq_single goal]
    · intro j _ hj
      rw [hrew_supp j hj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ goal))
  refine ⟨hg0, hgpos, ?_⟩
  rw [hsum_foil, hsum_true]
  exact mul_pos hlink_true hrew_pos

/-! ## 14. Width-Invariant Altricial Waking Sleep-Pressure Law (`S14`) -/

/-- Width-invariant Borbély waking adenosine Process-S drive
`(1 / 32) * awake * clipVal 0 1 ((3 / 8) + (1 / 2) * has_p + (3 / 4) * clipVal 0 1 act_sq) - (1 / 8) * s_gate`:
accumulates sleep pressure during awake uptime even on wide altricial newborn cortices (`192×48+`)
while saturating smoothly inside `[-16, 4] ⊆ [-32, 8]` at `lam_slp = 1 / 128`. -/
noncomputable def altricialSleepDrive (awake has_p act_sq s_gate : ℝ) : ℝ :=
  (1 / 32) * awake * clipVal 0 1 ((3 / 8) + (1 / 2) * has_p + (3 / 4) * clipVal 0 1 act_sq) -
    (1 / 8) * s_gate

/-- **Width-Invariant Altricial Waking Sleep Charge & Forward Box Invariance (`S14`):**
1. When awake (`awake = 1, s_gate = 0`) below `Z < 3 / 2`, `Z_sleep` strictly increases at every
   cortical width (`d_lat = 24 .. 8,192+`) even before newborn perceptual/motor norms bootstrap (`has_p ≥ 0`);
2. Across all `awake, s_gate ∈ [0, 1]` and `Z ∈ [-32, 8]`, `leakyFieldStep dt (1 / 128) Z` preserves `[-32, 8]`. -/
theorem altricialSleepDrive_charges_awake_and_stays_in_box
    (dt Z awake has_p act_sq s_gate : ℝ)
    (hdt : 0 < dt) (hstab : dt * (1 / 128) ≤ 1)
    (haw : 0 ≤ awake ∧ awake ≤ 1) (hp : 0 ≤ has_p)
    (hsg : 0 ≤ s_gate ∧ s_gate ≤ 1) (hZ : -32 ≤ Z ∧ Z ≤ 8) :
    (Z < 3 / 2 → Z < leakyFieldStep dt (1 / 128) Z (altricialSleepDrive 1 has_p act_sq 0)) ∧
      (-32 ≤ leakyFieldStep dt (1 / 128) Z (altricialSleepDrive awake has_p act_sq s_gate) ∧
        leakyFieldStep dt (1 / 128) Z (altricialSleepDrive awake has_p act_sq s_gate) ≤ 8) := by
  have hact0 : 0 ≤ clipVal 0 1 act_sq := (clipVal_mem_Icc 0 1 act_sq (by norm_num)).1
  set raw_w : ℝ := (3 / 8) + (1 / 2) * has_p + (3 / 4) * clipVal 0 1 act_sq
  have hraw_lo : (3 : ℝ) / 8 ≤ raw_w := by
    dsimp [raw_w]
    linarith
  have hcw_bnd : 0 ≤ clipVal 0 1 raw_w ∧ clipVal 0 1 raw_w ≤ 1 :=
    clipVal_mem_Icc 0 1 raw_w (by norm_num)
  have hcw_ge : (3 : ℝ) / 8 ≤ clipVal 0 1 raw_w := by
    unfold clipVal
    exact le_min (le_trans hraw_lo (le_max_left _ _)) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro hZlt
    have hd_ge : (3 : ℝ) / 256 ≤ altricialSleepDrive 1 has_p act_sq 0 := by
      unfold altricialSleepDrive
      change (3 : ℝ) / 256 ≤ (1 / 32) * 1 * clipVal 0 1 raw_w - (1 / 8) * 0
      linarith
    have hrate : 0 < altricialSleepDrive 1 has_p act_sq 0 - (1 / 128) * Z := by linarith
    have hstep :
        leakyFieldStep dt (1 / 128) Z (altricialSleepDrive 1 has_p act_sq 0) - Z =
          dt * (altricialSleepDrive 1 has_p act_sq 0 - (1 / 128) * Z) := by
      unfold leakyFieldStep
      ring
    have hpos : 0 < dt * (altricialSleepDrive 1 has_p act_sq 0 - (1 / 128) * Z) :=
      mul_pos hdt hrate
    linarith
  · have haw_c0 : 0 ≤ awake * clipVal 0 1 raw_w := mul_nonneg haw.1 hcw_bnd.1
    have haw_c1 : awake * clipVal 0 1 raw_w ≤ 1 := by
      calc
        awake * clipVal 0 1 raw_w ≤ awake * 1 := mul_le_mul_of_nonneg_left hcw_bnd.2 haw.1
        _ = awake := mul_one _
        _ ≤ 1 := haw.2
    have hd_lo : -(1 : ℝ) / 8 ≤ altricialSleepDrive awake has_p act_sq s_gate := by
      unfold altricialSleepDrive
      change -(1 : ℝ) / 8 ≤ (1 / 32) * awake * clipVal 0 1 raw_w - (1 / 8) * s_gate
      linarith
    have hd_hi : altricialSleepDrive awake has_p act_sq s_gate ≤ (1 : ℝ) / 32 := by
      unfold altricialSleepDrive
      change (1 / 32) * awake * clipVal 0 1 raw_w - (1 / 8) * s_gate ≤ (1 : ℝ) / 32
      linarith
    set α : ℝ := dt * (1 / 128) with hα_def
    have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hstab
    have hZ_lo_mul : (1 - α) * (-32 : ℝ) ≤ (1 - α) * Z :=
      mul_le_mul_of_nonneg_left hZ.1 h1mα
    have hZ_hi_mul : (1 - α) * Z ≤ (1 - α) * (8 : ℝ) :=
      mul_le_mul_of_nonneg_left hZ.2 h1mα
    have hd_lo_mul : dt * (-(1 : ℝ) / 8) ≤ dt * altricialSleepDrive awake has_p act_sq s_gate :=
      mul_le_mul_of_nonneg_left hd_lo (le_of_lt hdt)
    have hd_hi_mul : dt * altricialSleepDrive awake has_p act_sq s_gate ≤ dt * ((1 : ℝ) / 32) :=
      mul_le_mul_of_nonneg_left hd_hi (le_of_lt hdt)
    unfold leakyFieldStep
    rw [← hα_def]
    have hα_dt1 : dt * (-(1 : ℝ) / 8) = -16 * α := by rw [hα_def]; ring
    have hα_dt2 : dt * ((1 : ℝ) / 32) = 4 * α := by rw [hα_def]; ring
    have hα_pos : 0 < α := by rw [hα_def]; linarith
    constructor <;> linarith

/-! ## 15. Generalized Multi-Drive Deliberation & Epistemic Cognitive-Map Routing (`S15`) -/

/-- Four-channel generalized endogenous deliberation gate on `[0, 1]`:
unifies acute hazard/serotonergic caution with awake (1) unified bodily/allostatic deficit
(`hunger + structural wear I_int < 7/8 + chronic stress H_cort > 1/8`), (2) Byrnes plan-veto
impasse (`g_discard > 1/8`), (3) high-stakes reward-pain epistemic conflict (`8 * v_rew * v_pain`),
and (4) surplus-gated intrinsic curiosity (`H_vigor * (1 - H_cort) * relu(nov_prod - 1/64)`). -/
noncomputable def generalizedDelibGate
    (v_pain nm_5ht awake bs b I_int H_cort g_discard v_rew H_vigor nov_prod : ℝ) : ℝ :=
  clipVal 0 1
    ((v_pain + reluVal (nm_5ht - 1 / 2)) +
      awake *
        ((1 / 2) * (2 * reluVal (bs - b) + 2 * reluVal (7 / 8 - I_int) + reluVal (H_cort - 1 / 8)) +
          2 * reluVal (g_discard - 1 / 8) +
          clipVal 0 1 (8 * v_rew * v_pain) +
          8 * H_vigor * (1 - H_cort) * reluVal (nov_prod - 1 / 64)))

/-- **Generalized Deliberation Gate Rest Silence & Four-Drive Activation Law (`S15`):**
1. Bounded in `[0, 1]`;
2. Vanishes identically (`= 0`) at sated, intact, unstressed, un-vetoed, unambiguous, familiar rest;
3. Opens strictly `> 0` under non-hunger somatic integrity wear (`I_low < 7 / 8`) even when full (`bs ≤ b`);
4. Opens strictly `> 0` under Byrnes plan-discard impasse (`1 / 8 < g_imp`);
5. Opens strictly `> 0` under high-stakes reward-pain epistemic conflict (`0 < v_rew ∧ 0 < v_pain`);
6. Opens strictly `> 0` under thriving surplus novelty (`0 < H_vigor, H_cort < 1, 1 / 64 < nov_hi`). -/
theorem generalizedDelibGate_zero_at_rest_and_opens_across_four_drives
    (nm_5ht bs b I_int H_cort g_discard v_rew v_pain H_vigor nov_prod : ℝ)
    (h5ht : nm_5ht ≤ 1 / 2) (hb : bs ≤ b) (hI : 7 / 8 ≤ I_int)
    (hc : H_cort ≤ 1 / 8) (hd : g_discard ≤ 1 / 8) (hn : nov_prod ≤ 1 / 64) :
    (0 ≤ generalizedDelibGate v_pain nm_5ht 1 bs b I_int H_cort g_discard v_rew H_vigor nov_prod ∧
      generalizedDelibGate v_pain nm_5ht 1 bs b I_int H_cort g_discard v_rew H_vigor nov_prod ≤ 1) ∧
      generalizedDelibGate 0 nm_5ht 1 bs b I_int H_cort g_discard v_rew H_vigor nov_prod = 0 ∧
      (∀ I_low : ℝ, I_low < 7 / 8 →
        0 < generalizedDelibGate 0 nm_5ht 1 bs b I_low 0 0 v_rew 0 0) ∧
      (∀ g_imp : ℝ, 1 / 8 < g_imp →
        0 < generalizedDelibGate 0 0 1 bs b I_int 0 g_imp v_rew 0 0) ∧
      (0 < v_rew ∧ 0 < v_pain →
        0 < generalizedDelibGate v_pain 0 1 bs b I_int 0 0 v_rew 0 0) ∧
      (∀ nov_hi : ℝ, 0 < H_vigor → H_cort < 1 → 1 / 64 < nov_hi →
        0 < generalizedDelibGate 0 0 1 bs b I_int H_cort 0 0 H_vigor nov_hi) := by
  have hr_5ht : reluVal (nm_5ht - 1 / 2) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
  have hr_b : reluVal (bs - b) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
  have hr_I : reluVal (7 / 8 - I_int) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
  have hr_c : reluVal (H_cort - 1 / 8) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
  have hr_d : reluVal (g_discard - 1 / 8) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
  have hr_n : reluVal (nov_prod - 1 / 64) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
  have hc0 : clipVal 0 1 (0 : ℝ) = 0 := by unfold clipVal; norm_num
  have hr_neg_half : reluVal ((0 : ℝ) - 1 / 2) = 0 := by unfold reluVal; norm_num
  have hr_neg_eighth : reluVal ((0 : ℝ) - 1 / 8) = 0 := by unfold reluVal; norm_num
  have hr_neg_64 : reluVal ((0 : ℝ) - 1 / 64) = 0 := by unfold reluVal; norm_num
  refine ⟨clipVal_mem_Icc 0 1 _ (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · unfold generalizedDelibGate
    rw [hr_5ht, hr_b, hr_I, hr_c, hr_d, hr_n]
    simp [hc0]
  · intro I_low hIlow
    unfold generalizedDelibGate
    have hr_Il : reluVal (7 / 8 - I_low) = 7 / 8 - I_low := by
      unfold reluVal; exact max_eq_left (by linarith)
    rw [hr_5ht, hr_b, hr_Il, hr_neg_eighth, hr_neg_64]
    simp only [mul_zero, hc0, add_zero, zero_add, one_mul]
    unfold clipVal
    have hpos : 0 < (1 / 2) * (2 * (7 / 8 - I_low)) := by linarith
    exact lt_min (lt_of_lt_of_le hpos (le_max_left _ _)) (by norm_num)
  · intro g_imp hgimp
    unfold generalizedDelibGate
    have hr_gi : reluVal (g_imp - 1 / 8) = g_imp - 1 / 8 := by
      unfold reluVal; exact max_eq_left (by linarith)
    rw [hr_neg_half, hr_b, hr_I, hr_neg_eighth, hr_gi, hr_neg_64]
    simp only [mul_zero, hc0, add_zero, zero_add, one_mul]
    unfold clipVal
    have hpos : 0 < 2 * (g_imp - 1 / 8) := by linarith
    exact lt_min (lt_of_lt_of_le hpos (le_max_left _ _)) (by norm_num)
  · rintro ⟨hvr, hvp⟩
    unfold generalizedDelibGate
    rw [hr_neg_half, hr_b, hr_I, hr_neg_eighth, hr_neg_64]
    have hprod : 0 < 8 * v_rew * v_pain := by nlinarith
    have hc_pos : 0 ≤ clipVal 0 1 (8 * v_rew * v_pain) :=
      (clipVal_mem_Icc 0 1 _ (by norm_num)).1
    unfold clipVal at *
    have hsum_pos :
        0 < (v_pain + 0) + 1 * ((1 / 2) * (2 * 0 + 2 * 0 + 0) + 2 * 0 +
          min (max (8 * v_rew * v_pain) 0) 1 + 8 * 0 * (1 - 0) * 0) := by linarith
    exact lt_min (lt_of_lt_of_le hsum_pos (le_max_left _ _)) (by norm_num)
  · intro nov_hi hvig hcort1 hnov
    unfold generalizedDelibGate
    have hr_nh : reluVal (nov_hi - 1 / 64) = nov_hi - 1 / 64 := by
      unfold reluVal; exact max_eq_left (by linarith)
    rw [hr_neg_half, hr_b, hr_I, hr_c, hr_neg_eighth, hr_nh]
    have h1mc : 0 < 1 - H_cort := by linarith
    have hnd : 0 < nov_hi - 1 / 64 := by linarith
    have hcur_pos : 0 < 8 * H_vigor * (1 - H_cort) * (nov_hi - 1 / 64) :=
      mul_pos (mul_pos (by linarith) h1mc) hnd
    have hrew0 : clipVal 0 1 (8 * (0 : ℝ) * 0) = 0 := by unfold clipVal; norm_num
    rw [hrew0]
    unfold clipVal
    have hsum_pos :
        0 < (0 + 0) + 1 * ((1 / 2) * (2 * 0 + 2 * 0 + 0) + 2 * 0 + 0 +
          8 * H_vigor * (1 - H_cort) * (nov_hi - 1 / 64)) := by linarith
    exact lt_min (lt_of_lt_of_le hsum_pos (le_max_left _ _)) (by norm_num)

/-- Generalized state-conditioned, working-memory-chained & epistemic backward cognitive-map target
`clipVal (-1) 1 ((1 - epist_need) * clipVal (-1) 1 (val_vec i) + (1 / 2) * wm0 i + 4 * epist_need * reluVal (w_epist i))`. -/
noncomputable def epistemicMapTarget {L : ℕ}
    (epist_need : ℝ) (val_vec wm0 w_epist : Fin L → ℝ) (i : Fin L) : ℝ :=
  clipVal (-1) 1
    ((1 - epist_need) * clipVal (-1) 1 (val_vec i) +
      (1 / 2) * wm0 i +
      4 * epist_need * reluVal (w_epist i))

/-- **Source-Directed Epistemic Foraging vs. Unambiguous Direct Goal Routing (`S15`):**
1. Under missing-fact epistemic conflict (`epist_need = 1`), backward preimage `W_rel^T (epistemicMapTarget 1 ...)`
   strictly selects `door_info` (leading to diagnostic `info_room` where `w_epist > 0`) over **both**
   non-informative `door_decoy` (`w_epist ≤ 0`) and blind `door_food` (`0` premature gamble);
2. Once facts are known or choice is unambiguous (`epist_need = 0`), `W_rel^T (epistemicMapTarget 0 ...)`
   strictly selects `door_food` over `door_info` (`0` superstitious archive detour). -/
theorem epistemicBackwardPreimage_routes_to_info_source_and_quenches_when_known
    {L : ℕ} (W_rel : Fin L → Fin L → ℝ) (val_vec w_epist : Fin L → ℝ)
    (info_room food_room door_info door_decoy door_food : Fin L)
    (hep_pos : 0 < w_epist info_room)
    (hep_other : ∀ j : Fin L, j ≠ info_room → w_epist j ≤ 0)
    (hval_pos : 0 < clipVal (-1) 1 (val_vec food_room))
    (hval_supp : ∀ j : Fin L, j ≠ food_room → val_vec j = 0)
    (hrel_info : 0 < W_rel info_room door_info)
    (hrel_info_d : W_rel info_room door_decoy = 0)
    (hrel_info_f : W_rel info_room door_food = 0)
    (hrel_food : 0 < W_rel food_room door_food)
    (hrel_food_i : W_rel food_room door_info = 0) :
    (∑ j : Fin L, W_rel j door_decoy * epistemicMapTarget 1 val_vec (fun _ => 0) w_epist j) <
        (∑ j : Fin L, W_rel j door_info * epistemicMapTarget 1 val_vec (fun _ => 0) w_epist j) ∧
      (∑ j : Fin L, W_rel j door_food * epistemicMapTarget 1 val_vec (fun _ => 0) w_epist j) <
        (∑ j : Fin L, W_rel j door_info * epistemicMapTarget 1 val_vec (fun _ => 0) w_epist j) ∧
      (∑ j : Fin L, W_rel j door_info * epistemicMapTarget 0 val_vec (fun _ => 0) w_epist j) <
        (∑ j : Fin L, W_rel j door_food * epistemicMapTarget 0 val_vec (fun _ => 0) w_epist j) := by
  have hep_zero : ∀ j : Fin L, j ≠ info_room → epistemicMapTarget 1 val_vec (fun _ => 0) w_epist j = 0 := by
    intro j hj
    unfold epistemicMapTarget
    have hr0 : reluVal (w_epist j) = 0 := by
      unfold reluVal; exact max_eq_right (hep_other j hj)
    rw [hr0]
    unfold clipVal
    norm_num
  have hep_info_pos : 0 < epistemicMapTarget 1 val_vec (fun _ => 0) w_epist info_room := by
    unfold epistemicMapTarget
    have hrp : reluVal (w_epist info_room) = w_epist info_room := by
      unfold reluVal; exact max_eq_left (le_of_lt hep_pos)
    rw [hrp]
    unfold clipVal
    have h4 : 0 < (1 - (1 : ℝ)) * min (max (val_vec info_room) (-1)) 1 + (1 / 2) * 0 + 4 * 1 * w_epist info_room := by
      linarith
    have hmax : 0 < max ((1 - (1 : ℝ)) * min (max (val_vec info_room) (-1)) 1 + (1 / 2) * 0 + 4 * 1 * w_epist info_room) (-1) :=
      lt_of_lt_of_le h4 (le_max_left _ _)
    exact lt_min hmax (by norm_num)
  have hsum_1 : ∀ d : Fin L,
      (∑ j : Fin L, W_rel j d * epistemicMapTarget 1 val_vec (fun _ => 0) w_epist j) =
        W_rel info_room d * epistemicMapTarget 1 val_vec (fun _ => 0) w_epist info_room := by
    intro d
    rw [Finset.sum_eq_single info_room]
    · intro j _ hj
      rw [hep_zero j hj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ info_room))
  have hval_zero : ∀ j : Fin L, j ≠ food_room → epistemicMapTarget 0 val_vec (fun _ => 0) w_epist j = 0 := by
    intro j hj
    unfold epistemicMapTarget
    rw [hval_supp j hj]
    unfold clipVal
    norm_num
  have hval_food_pos : 0 < epistemicMapTarget 0 val_vec (fun _ => 0) w_epist food_room := by
    unfold epistemicMapTarget
    set cv := clipVal (-1) 1 (val_vec food_room)
    have hcv_hi : cv ≤ 1 := (clipVal_mem_Icc (-1) 1 (val_vec food_room) (by norm_num)).2
    have hlin : (1 - (0 : ℝ)) * cv + (1 / 2) * 0 + 4 * 0 * reluVal (w_epist food_room) = cv := by ring
    rw [hlin]
    unfold clipVal
    have hmax : 0 < max cv (-1) := lt_of_lt_of_le hval_pos (le_max_left _ _)
    exact lt_min hmax (by norm_num)
  have hsum_0 : ∀ d : Fin L,
      (∑ j : Fin L, W_rel j d * epistemicMapTarget 0 val_vec (fun _ => 0) w_epist j) =
        W_rel food_room d * epistemicMapTarget 0 val_vec (fun _ => 0) w_epist food_room := by
    intro d
    rw [Finset.sum_eq_single food_room]
    · intro j _ hj
      rw [hval_zero j hj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ food_room))
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_1 door_decoy, hsum_1 door_info, hrel_info_d, zero_mul]
    exact mul_pos hrel_info hep_info_pos
  · rw [hsum_1 door_food, hsum_1 door_info, hrel_info_f, zero_mul]
    exact mul_pos hrel_info hep_info_pos
  · rw [hsum_0 door_info, hsum_0 door_food, hrel_food_i, zero_mul]
    exact mul_pos hrel_food hval_food_pos

/-- **Port-Blind `$S_L$` Wire-Permutation Equivariance of `epistemicMapTarget` (`D4`, `S15`):** -/
theorem permVec_epistemicMapTarget_equivariant
    {L : ℕ} (σ : Equiv.Perm (Fin L)) (epist_need : ℝ) (val_vec wm0 w_epist : Fin L → ℝ) :
    epistemicMapTarget epist_need (permVec σ val_vec) (permVec σ wm0) (permVec σ w_epist) =
      permVec σ (epistemicMapTarget epist_need val_vec wm0 w_epist) := by
  funext i
  rfl

/-! ## 16. Graded Multi-Fact Vector Sufficiency & Coordinate-Wise Missing-Target Cancellation (`S16`) -/

/-- Continuous graded epistemic need comparing unresolved conflict tension `u_epist` against the
measured epistemic utility `i_held = w_epist · wm_held` of facts currently held across working memory
(zero boolean `info_latched` / `conflict_latched` flip-flops). -/
noncomputable def gradedEpistemicNeed (u_epist i_held : ℝ) : ℝ :=
  clipVal 0 1 (2 * reluVal (u_epist - i_held))

/-- **Graded Vector Epistemic Sufficiency & Multi-Fact Persistence Law (`S16`):**
1. Bounded in `[0, 1]`;
2. Vanishes (`= 0`) whenever conflict tension `u_epist = 0` (`i_1 ≥ 0`);
3. Opens strictly (`> 0`) under unresolved conflict with zero/distractor working memory (`i_held = 0`);
4. **Multi-fact graded persistence**: when Fact 1 supplies partial diagnostic utility `0 < i_1 < u_epist`,
   `0 < gradedEpistemicNeed u_epist i_1` (remains strictly active to seek Fact 2 rather than shutting off after 1 visit);
5. **Multi-fact cumulative quench**: once Fact 2 joins working memory so `u_epist ≤ i_1 + i_2`,
   `gradedEpistemicNeed u_epist (i_1 + i_2) = 0`. -/
theorem gradedEpistemicNeed_partial_persists_and_multiFact_quenches
    (u_epist i_1 i_2 : ℝ) (hu : 0 < u_epist) (hi1_pos : 0 < i_1)
    (hi1_lt : i_1 < u_epist) (hsum : u_epist ≤ i_1 + i_2) :
    (0 ≤ gradedEpistemicNeed u_epist i_1 ∧ gradedEpistemicNeed u_epist i_1 ≤ 1) ∧
      gradedEpistemicNeed 0 i_1 = 0 ∧
      0 < gradedEpistemicNeed u_epist 0 ∧
      0 < gradedEpistemicNeed u_epist i_1 ∧
      gradedEpistemicNeed u_epist (i_1 + i_2) = 0 := by
  refine ⟨clipVal_mem_Icc 0 1 _ (by norm_num), ?_, ?_, ?_, ?_⟩
  · unfold gradedEpistemicNeed
    have hr : reluVal (0 - i_1) = 0 := by unfold reluVal; exact max_eq_right (by linarith)
    rw [hr]; unfold clipVal; norm_num
  · unfold gradedEpistemicNeed
    have hr : reluVal (u_epist - 0) = u_epist := by unfold reluVal; simp [le_of_lt hu]
    rw [hr]; unfold clipVal
    have hmax : 0 < max (2 * u_epist) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact lt_min hmax (by norm_num)
  · unfold gradedEpistemicNeed
    have hr : reluVal (u_epist - i_1) = u_epist - i_1 := by
      unfold reluVal; exact max_eq_left (by linarith)
    rw [hr]; unfold clipVal
    have hmax : 0 < max (2 * (u_epist - i_1)) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact lt_min hmax (by norm_num)
  · unfold gradedEpistemicNeed
    have hr : reluVal (u_epist - (i_1 + i_2)) = 0 := by
      unfold reluVal; exact max_eq_right (by linarith)
    rw [hr]; unfold clipVal; norm_num

/-- Coordinate-wise missing-target cancellation: subtracts features already present in current
perception `x_i` OR already held in working memory `wm_i` without touching orthogonal unvisited subgoals. -/
noncomputable def missingTargetCoord (q_i x_i wm_i : ℝ) : ℝ :=
  clipVal (-1) 1 (q_i * clipVal 0 1 (reluVal (1 - 2 * reluVal (q_i * (x_i + wm_i)))))

/-- Vector lift of `missingTargetCoord` across latent dimension `L`. -/
noncomputable def missingTargetVec {L : ℕ} (q x wm : Fin L → ℝ) : Fin L → ℝ :=
  fun i => missingTargetCoord (q i) (x i) (wm i)

/-- **Coordinate-Wise Acquired-Fact Cancellation & Orthogonal-Subgoal Preservation Law (`S16`):**
1. Bounded in `[-1, 1]`;
2. **Acquired-fact cancellation**: on any coordinate already held in working memory or on-screen
   (`1 / 2 ≤ q_i * (x_i + wm_i)`), `missingTargetCoord q_i x_i wm_i = 0` (stops routing back to a read archive);
3. **Unvisited-subgoal preservation**: on any orthogonal coordinate not yet seen or held (`x_j = 0, wm_j = 0`),
   `missingTargetCoord q_j 0 0 = q_j` for all `q_j ∈ [-1, 1]` (`100%` of Archive 2 / Food preserved). -/
theorem missingTargetCoord_cancels_acquired_and_preserves_unvisited
    (q_i x_i wm_i : ℝ) (hq : -1 ≤ q_i ∧ q_i ≤ 1) :
    (-1 ≤ missingTargetCoord q_i x_i wm_i ∧ missingTargetCoord q_i x_i wm_i ≤ 1) ∧
      ((1 : ℝ) / 2 ≤ q_i * (x_i + wm_i) → missingTargetCoord q_i x_i wm_i = 0) ∧
      missingTargetCoord q_i 0 0 = q_i := by
  refine ⟨clipVal_mem_Icc (-1) 1 _ (by norm_num), ?_, ?_⟩
  · intro h_acq
    unfold missingTargetCoord
    have hr1 : reluVal (q_i * (x_i + wm_i)) = q_i * (x_i + wm_i) := by
      unfold reluVal; exact max_eq_left (by linarith)
    rw [hr1]
    have hr2 : reluVal (1 - 2 * (q_i * (x_i + wm_i))) = 0 := by
      unfold reluVal; exact max_eq_right (by linarith)
    rw [hr2]
    have hc0 : clipVal 0 1 (0 : ℝ) = 0 := by unfold clipVal; norm_num
    rw [hc0, mul_zero]
    unfold clipVal; norm_num
  · unfold missingTargetCoord
    have hz : q_i * ((0 : ℝ) + 0) = 0 := by ring
    rw [hz]
    have hr0 : reluVal (0 : ℝ) = 0 := by unfold reluVal; norm_num
    rw [hr0]
    have h1 : (1 : ℝ) - 2 * 0 = 1 := by ring
    rw [h1]
    have hr1 : reluVal (1 : ℝ) = 1 := by unfold reluVal; norm_num
    rw [hr1]
    have hc1 : clipVal 0 1 (1 : ℝ) = 1 := by unfold clipVal; norm_num
    rw [hc1, mul_one]
    unfold clipVal
    rw [max_eq_left hq.1, min_eq_left hq.2]

/-- **Port-Blind `$S_L$` Wire-Permutation Equivariance of `missingTargetVec` (`D4`, `S16`):** -/
theorem permVec_missingTargetVec_equivariant
    {L : ℕ} (σ : Equiv.Perm (Fin L)) (q x wm : Fin L → ℝ) :
    missingTargetVec (permVec σ q) (permVec σ x) (permVec σ wm) =
      permVec σ (missingTargetVec q x wm) := by
  funext i
  rfl

/-! ## 17. Unlabeled `$S_{B_{\mathrm{wm}}}$`-Equivariant Working-Memory Chart Fiber (`S17`, Stage 1 De-Enumeration) -/

/-- Action of a chart-index permutation `σ ∈ S_B` on the leading unlabeled chart axis of `M : Fin B → Fin L → ℝ`
(matching `permVec σ w b = w (σ.symm b)`). -/
def permFiber {B L : ℕ} (σ : Equiv.Perm (Fin B)) (M : Fin B → Fin L → ℝ) : Fin B → Fin L → ℝ :=
  fun b j => M (σ.symm b) j

/-- Per-chart gated working-memory update `(1 - dt * lam * G_b) * M_{b,j} + dt * lam * (G_b * T_{b,j})`. -/
def chartFiberWMStep (dt lam : ℝ) {B L : ℕ} (G : Fin B → ℝ) (M T : Fin B → Fin L → ℝ) :
    Fin B → Fin L → ℝ :=
  fun b j => (1 - dt * lam * G b) * M b j + dt * lam * (G b * T b j)

/-- Per-chart working-memory L1 occupancy `clipVal 0 1 ((6 / L) * ∑_j |M_{b,j}|)`. -/
noncomputable def chartFiberOcc {B L : ℕ} (M : Fin B → Fin L → ℝ) : Fin B → ℝ :=
  fun b => clipVal 0 1 (((6 : ℝ) / L) * ∑ j : Fin L, |M b j|)

/-- Active-mass normalized working-memory readout `(∑_b w_b * M_{b,j}) / (1 + reluVal ((∑_b w_b) - 1) + eps)`
preventing empty-chart `1 / B` dilution across uncapped co-scaled `B_wm = max(4, d_lat // 8)`. -/
noncomputable def activeMassWMReadout {B L : ℕ}
    (M : Fin B → Fin L → ℝ) (w : Fin B → ℝ) (eps : ℝ) : Fin L → ℝ :=
  fun j =>
    clipVal (-1) 1
      ((∑ b : Fin B, w b * M b j) / (1 + reluVal ((∑ b : Fin B, w b) - 1) + eps))

/-- **Chart-Fiber Working-Memory Box Invariance, Zero-Drift Occlusion Hold & Achievement Clear (`S17`):**
1. Preserves `[-1, 1]` across all `B × L` entries under `0 ≤ dt, 0 ≤ lam, dt * lam ≤ 1` and `G_b ∈ [0, 1]`;
2. Holds exact `0` drift under sensory occlusion / distraction whenever `G_b = 0`;
3. Contracts cleanly by `(1 - dt * lam * G_b)` upon goal achievement / sleep clear (`T_{b,j} = 0`). -/
theorem chartFiberWMStep_mem_Icc_hold_and_clear
    (dt lam : ℝ) {B L : ℕ} (G : Fin B → ℝ) (M T : Fin B → Fin L → ℝ)
    (hdt : 0 ≤ dt) (hlam : 0 ≤ lam) (hcfl : dt * lam ≤ 1)
    (hG : ∀ b, 0 ≤ G b ∧ G b ≤ 1)
    (hM : ∀ b j, -1 ≤ M b j ∧ M b j ≤ 1)
    (hT : ∀ b j, -1 ≤ T b j ∧ T b j ≤ 1) :
    (∀ b j,
      -1 ≤ chartFiberWMStep dt lam G M T b j ∧
        chartFiberWMStep dt lam G M T b j ≤ 1) ∧
      (∀ b j, G b = 0 → chartFiberWMStep dt lam G M T b j = M b j) ∧
      (∀ b j, T b j = 0 → chartFiberWMStep dt lam G M T b j = (1 - dt * lam * G b) * M b j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b j
    unfold chartFiberWMStep
    set α := dt * lam * G b
    have hdl_nn : 0 ≤ dt * lam := mul_nonneg hdt hlam
    have hα0 : 0 ≤ α := mul_nonneg hdl_nn (hG b).1
    have hα1 : α ≤ 1 := by
      calc
        dt * lam * G b ≤ dt * lam * 1 := mul_le_mul_of_nonneg_left (hG b).2 hdl_nn
        _ = dt * lam := mul_one _
        _ ≤ 1 := hcfl
    have h1mα : 0 ≤ 1 - α := by linarith
    have heq : (1 - dt * lam * G b) * M b j + dt * lam * (G b * T b j) =
        (1 - α) * M b j + α * T b j := by
      dsimp [α]; ring
    rw [heq]
    constructor
    · nlinarith [(hM b j).1, (hT b j).1]
    · nlinarith [(hM b j).2, (hT b j).2]
  · intro b j hGb
    unfold chartFiberWMStep
    rw [hGb]
    ring
  · intro b j hTb
    unfold chartFiberWMStep
    rw [hTb]
    ring

/-- **Unlabeled `$S_{B_{\mathrm{wm}}}$` Chart-Permutation Invariance & Equivariance (`D4`, `S17`):**
Permuting the unlabeled chart axis by any `σ ∈ S_B`:
1. Leaves `activeMassWMReadout` strictly invariant (`0` index-0 privilege);
2. Commutes (`0` residual) with per-chart occupancy `chartFiberOcc`;
3. Commutes (`0` residual) with the gated chart update `chartFiberWMStep`. -/
theorem permFiber_chartWM_equivariant
    {B L : ℕ} (σ : Equiv.Perm (Fin B)) (dt lam eps : ℝ)
    (G w : Fin B → ℝ) (M T : Fin B → Fin L → ℝ) :
    activeMassWMReadout (permFiber σ M) (permVec σ w) eps = activeMassWMReadout M w eps ∧
      chartFiberOcc (permFiber σ M) = permVec σ (chartFiberOcc M) ∧
      chartFiberWMStep dt lam (permVec σ G) (permFiber σ M) (permFiber σ T) =
        permFiber σ (chartFiberWMStep dt lam G M T) := by
  refine ⟨?_, ?_, ?_⟩
  · funext j
    unfold activeMassWMReadout permFiber permVec
    have hnum : (∑ b : Fin B, w (σ.symm b) * M (σ.symm b) j) = ∑ b : Fin B, w b * M b j :=
      Equiv.sum_comp σ.symm (fun b => w b * M b j)
    have hden : (∑ b : Fin B, w (σ.symm b)) = ∑ b : Fin B, w b :=
      Equiv.sum_comp σ.symm w
    rw [hnum, hden]
  · funext b
    rfl
  · funext b j
    rfl

/-- **Zero-Shot Cross-Chart Policy Transfer vs. Enumerated Slot Zero-Transfer (`S17`):**
1. Under `activeMassWMReadout` (`eps = 0`) and one shared policy matrix `W_pol : Fin A → Fin L → ℝ`,
   a single active goal `v` stored in Chart `b1` produces the **exact same** motor action drive as
   when stored in any other Chart `b2` (`100%` zero-shot cross-chart skill transfer across all `B` charts);
2. By contrast, a slot-enumerated policy `W_enum : Fin B → Fin A → Fin L → ℝ` trained only while the
   goal occupied `b1` (`W_enum b2 = 0` for `b2 ≠ b1`) produces `0` motor drive when the goal lands in `b2`. -/
theorem sharedWMPolicy_zeroShot_crossChart_transfer
    {B A L : ℕ} (W_pol : Fin A → Fin L → ℝ) (W_enum : Fin B → Fin A → Fin L → ℝ)
    (v : Fin L → ℝ) (b1 b2 : Fin B)
    (huntrained : W_enum b2 = fun _ _ => 0) :
    (let M1 : Fin B → Fin L → ℝ := fun b j => if b = b1 then v j else 0
     let M2 : Fin B → Fin L → ℝ := fun b j => if b = b2 then v j else 0
     let w1 : Fin B → ℝ := fun b => if b = b1 then 1 else 0
     let w2 : Fin B → ℝ := fun b => if b = b2 then 1 else 0
     (fun a : Fin A => ∑ j : Fin L, W_pol a j * activeMassWMReadout M1 w1 0 j) =
       (fun a : Fin A => ∑ j : Fin L, W_pol a j * activeMassWMReadout M2 w2 0 j) ∧
     (fun a : Fin A => ∑ j : Fin L, W_enum b2 a j * M2 b2 j) = (fun _ => 0)) := by
  dsimp only
  have h_one_chart : ∀ (b0 : Fin B) (j : Fin L),
      activeMassWMReadout (fun b k => if b = b0 then v k else 0) (fun b => if b = b0 then 1 else 0) 0 j =
        clipVal (-1) 1 (v j) := by
    intro b0 j
    unfold activeMassWMReadout
    have hsum_v :
        (∑ b : Fin B, (if b = b0 then (1 : ℝ) else 0) * (if b = b0 then v j else 0)) = v j := by
      rw [Finset.sum_eq_single b0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ b0))
    have hsum_w : (∑ b : Fin B, (if b = b0 then (1 : ℝ) else 0)) = 1 := by
      rw [Finset.sum_eq_single b0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ b0))
    rw [hsum_v, hsum_w]
    have hr0 : reluVal ((1 : ℝ) - 1) = 0 := by unfold reluVal; norm_num
    rw [hr0]
    simp
  constructor
  · funext a
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [h_one_chart b1 j, h_one_chart b2 j]
  · funext a
    rw [huntrained]
    simp

/-! ## 18. Shared-Lexicon Relational Nerve Syntax & Inhibition-of-Return Sequential Production (`S18`, Stage 2 De-Enumeration) -/

/-- Position-independent shared lexical projection `clipVal (-1) 1 ((4 / C) * ∑_k W_{j,k} * tok_k)`. -/
noncomputable def sharedLexProj {L C : ℕ} (W_lex : Fin L → Fin C → ℝ) (tok : Fin C → ℝ) : Fin L → ℝ :=
  fun j => clipVal (-1) 1 (((4 : ℝ) / C) * ∑ k : Fin C, W_lex j k * tok k)

/-- Directed `1`-chain relational binding of consecutive grounded concepts `(prev → cur)`. -/
noncomputable def relationalOneChain {L : ℕ}
    (W_rel : Fin L → Fin L → ℝ) (cur prev : Fin L → ℝ) : Fin L → ℝ :=
  fun j => clipVal (-1) 1 (cur j + ∑ k : Fin L, W_rel j k * prev k)

/-- Unspoken active working-memory production weight `(1 - ior_b) * occ_b`. -/
def unspokenChartWeight {B : ℕ} (ior occ : Fin B → ℝ) : Fin B → ℝ :=
  fun b => (1 - ior b) * occ b

/-- **Zero-Shot Positional Lexical Transfer & `$S_L \times S_C$` Equivariance (`S18`):**
1. Bounded in `[-1, 1]`;
2. `S_L × S_C` permutation-equivariant (`0` wire/channel privilege);
3. Any word grounded once in `W_lex` maps to the exact same chart representation across isolated barks,
   utterance head (`phrase_cont = 0`), and utterance tail (`phrase_cont = 1`), whereas an enumerated
   role-specific matrix `W_r0 = 0` trained only on single-word barks produces `0` understanding at head. -/
theorem sharedLexicon_zeroShot_positional_transfer
    {L C : ℕ} (σ_L : Equiv.Perm (Fin L)) (σ_C : Equiv.Perm (Fin C))
    (W_lex W_r0 : Fin L → Fin C → ℝ) (tok : Fin C → ℝ)
    (h0 : W_r0 = fun _ _ => 0) :
    (∀ j, -1 ≤ sharedLexProj W_lex tok j ∧ sharedLexProj W_lex tok j ≤ 1) ∧
      sharedLexProj (fun j k => W_lex (σ_L.symm j) (σ_C.symm k)) (permVec σ_C tok) =
        permVec σ_L (sharedLexProj W_lex tok) ∧
      (fun j : Fin L => ∑ k : Fin C, W_r0 j k * tok k) = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact clipVal_mem_Icc (-1) 1 _ (by norm_num)
  · funext j
    unfold sharedLexProj permVec
    have hsum :
        (∑ k : Fin C, W_lex (σ_L.symm j) (σ_C.symm k) * tok (σ_C.symm k)) =
          ∑ k : Fin C, W_lex (σ_L.symm j) k * tok k :=
      Equiv.sum_comp σ_C.symm (fun k => W_lex (σ_L.symm j) k * tok k)
    rw [hsum]
  · funext j
    rw [h0]
    simp

/-- **Directed `1`-Chain Non-Commutativity Inside an Unlabeled Commutative Chart Sum (`S18`):**
Even inside an unlabeled `S_{B_wm}`-invariant working-memory sum (`Chart 1 + Chart 2`), an asymmetric
relational operator `W_rel` strictly separates forward sequence `[A → B]` (`cA + relationalOneChain W_rel cB cA`)
from reversed sequence `[B → A]` (`cB + relationalOneChain W_rel cA cB`), breaking bag-of-words symmetry
without `W_role_0..2` slot indices. -/
theorem relationalOneChain_breaks_bagOfWords
    {L : ℕ} (W_rel : Fin L → Fin L → ℝ) (cA cB : Fin L → ℝ) (i : Fin L)
    (hA : cA i = 0) (hB : cB i = 1)
    (hW_A : (∑ k : Fin L, W_rel i k * cA k) = -(1 / 2))
    (hW_B : (∑ k : Fin L, W_rel i k * cB k) = 0) :
    cA i + relationalOneChain W_rel cB cA i ≠ cB i + relationalOneChain W_rel cA cB i := by
  unfold relationalOneChain
  rw [hA, hB, hW_A, hW_B]
  unfold clipVal
  norm_num

/-- **Phase-Free `$S_{B_{\mathrm{wm}}}$`-Equivariant Inhibition-of-Return Sequential Traversal (`D4`, `S18`):**
1. Commutes (`0` residual) with every chart permutation `σ ∈ S_B` (`0` index-0 or phase-counter privilege);
2. Preserves `[0, 1]` across all `B` charts;
3. Quenches already-spoken charts (`ior b = 1 → 0`) while passing unspoken active charts (`ior b' = 0 → occ b'`)
   so sequential production traverses arbitrary-length chart chains without `u_phase_1..2` step counters. -/
theorem spokenIoR_sequential_chart_traversal
    {B : ℕ} (σ : Equiv.Perm (Fin B)) (ior occ : Fin B → ℝ)
    (hior : ∀ b, 0 ≤ ior b ∧ ior b ≤ 1)
    (hocc : ∀ b, 0 ≤ occ b ∧ occ b ≤ 1) :
    unspokenChartWeight (permVec σ ior) (permVec σ occ) =
        permVec σ (unspokenChartWeight ior occ) ∧
      (∀ b, 0 ≤ unspokenChartWeight ior occ b ∧ unspokenChartWeight ior occ b ≤ 1) ∧
      (∀ b, ior b = 1 → unspokenChartWeight ior occ b = 0) ∧
      (∀ b, ior b = 0 → unspokenChartWeight ior occ b = occ b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext b
    rfl
  · intro b
    unfold unspokenChartWeight
    have h1m0 : 0 ≤ 1 - ior b := by linarith [(hior b).2]
    have h1m1 : 1 - ior b ≤ 1 := by linarith [(hior b).1]
    constructor
    · exact mul_nonneg h1m0 (hocc b).1
    · calc
        (1 - ior b) * occ b ≤ 1 * occ b := mul_le_mul_of_nonneg_right h1m1 (hocc b).1
        _ = occ b := one_mul _
        _ ≤ 1 := (hocc b).2
  · intro b hb1
    unfold unspokenChartWeight
    rw [hb1]
    ring
  · intro b hb0
    unfold unspokenChartWeight
    rw [hb0]
    ring

/-! ## 19. Recurrent Single-Wavefront Counterfactual Nerve Propagation & Gibsonian Affordance Pullback (`S19`, Stage 3 De-Enumeration) -/

/-- Dread-damped recurrent counterfactual branch wavefront target
`(1 - dread_b) * clipVal (-1) 1 ((1 - γ) * seed_{b,j} + γ * prop_{b,j})`. -/
def recurrentWavefrontTarget {B L : ℕ}
    (γ : ℝ) (dread : Fin B → ℝ) (seed prop : Fin B → Fin L → ℝ) : Fin B → Fin L → ℝ :=
  fun b j => (1 - dread b) * clipVal (-1) 1 ((1 - γ) * seed b j + γ * prop b j)

/-- Gibsonian state-affordance follow-up action pullback
`reluVal (∑_r W_bfa_{r,a} * (f_state_r * u_val_r))` (eliminating dedicated `W_slot_act_2` macro matrices). -/
noncomputable def affordancePullback {R A : ℕ}
    (W_bfa : Fin R → Fin A → ℝ) (f_state u_val : Fin R → ℝ) : Fin A → ℝ :=
  fun a => reluVal (∑ r : Fin R, W_bfa r a * (f_state r * u_val r))

/-- **Recurrent Counterfactual Wavefront Box Invariance, In-Flight Hazard Excision & `$S_B \times S_L$` Equivariance (`S19`):**
1. Preserves `[-1, 1]` across all `B × L` entries for all `γ ∈ [0, 1]` and `dread_b ∈ [0, 1]`;
2. Severs downstream propagation identically (`= 0`) whenever intermediate hazard `dread_b = 1` (`SA2` cut excision);
3. Commutes (`0` residual) with `S_B × S_L` (`permMat σ_B σ_L`) without `C_slot_h2 / C_slot_h3` horizon copies. -/
theorem recurrentWavefront_mem_Icc_and_hazard_excision
    {B L : ℕ} (σ_B : Equiv.Perm (Fin B)) (σ_L : Equiv.Perm (Fin L))
    (γ : ℝ) (dread : Fin B → ℝ) (seed prop : Fin B → Fin L → ℝ)
    (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    (hd : ∀ b, 0 ≤ dread b ∧ dread b ≤ 1) :
    (∀ b j,
      -1 ≤ recurrentWavefrontTarget γ dread seed prop b j ∧
        recurrentWavefrontTarget γ dread seed prop b j ≤ 1) ∧
      (∀ b j, dread b = 1 → recurrentWavefrontTarget γ dread seed prop b j = 0) ∧
      recurrentWavefrontTarget γ (permVec σ_B dread) (permMat σ_B σ_L seed) (permMat σ_B σ_L prop) =
        permMat σ_B σ_L (recurrentWavefrontTarget γ dread seed prop) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b j
    unfold recurrentWavefrontTarget
    have hc := clipVal_mem_Icc (-1) 1 ((1 - γ) * seed b j + γ * prop b j) (by norm_num)
    have h1m0 : 0 ≤ 1 - dread b := by linarith [(hd b).2]
    have h1m1 : 1 - dread b ≤ 1 := by linarith [(hd b).1]
    constructor
    · nlinarith [hc.1, hc.2, h1m0, h1m1]
    · nlinarith [hc.1, hc.2, h1m0, h1m1]
  · intro b j hb1
    unfold recurrentWavefrontTarget
    rw [hb1]
    ring
  · funext b j
    rfl

/-- **Gibsonian State-Affordance Pullback Solves 2-Step Tool Prerequisites Without `W_slot_act_2` (`S19`):**
Pulling reward direction `u_val` back through bilinear state-action physics `(W_bfa, f_state)` activates
follow-up tool action `a_strike` (`> 0`) at imagined armed state `f_armed` while vanishing (`= 0`) at
empty-handed state `f_empty`, with `0` dedicated Horizon-2 action matrices. -/
theorem gibsonianAffordancePullback_solves_twoStep
    {R A : ℕ} (W_bfa : Fin R → Fin A → ℝ) (f_armed f_empty u_val : Fin R → ℝ)
    (r0 : Fin R) (a_strike : Fin A)
    (hf_arm : ∀ r, f_armed r = if r = r0 then 1 else 0)
    (hf_emp : ∀ r, f_empty r = if r = r0 then -1 else 0)
    (hu : u_val r0 > 0) (ha : W_bfa r0 a_strike > 0) :
    affordancePullback W_bfa f_armed u_val a_strike > 0 ∧
      affordancePullback W_bfa f_empty u_val a_strike = 0 := by
  unfold affordancePullback reluVal
  have hsum_arm : (∑ r : Fin R, W_bfa r a_strike * (f_armed r * u_val r)) = W_bfa r0 a_strike * u_val r0 := by
    have h1 : ∀ r : Fin R, W_bfa r a_strike * (f_armed r * u_val r) = if r = r0 then W_bfa r0 a_strike * u_val r0 else 0 := by
      intro r
      rw [hf_arm r]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h1]
    simp
  have hsum_emp : (∑ r : Fin R, W_bfa r a_strike * (f_empty r * u_val r)) = -(W_bfa r0 a_strike * u_val r0) := by
    have h2 : ∀ r : Fin R, W_bfa r a_strike * (f_empty r * u_val r) = if r = r0 then -(W_bfa r0 a_strike * u_val r0) else 0 := by
      intro r
      rw [hf_emp r]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h2]
    simp
  rw [hsum_arm, hsum_emp]
  have hpos : 0 < W_bfa r0 a_strike * u_val r0 := mul_pos ha hu
  constructor
  · exact lt_max_of_lt_left hpos
  · exact max_eq_right (by linarith)

/-! ## 20. `$S_2$`-Equivariant Bilateral Effector Fiber, Hollow Exchange & Zero-CrossTalk 2D Spinal Oja (`S20`, Stage 4 De-Enumeration) -/

/-- Hollow partner-exchange coupling across the `2`-limb bilateral fiber `(J_off @ Y)_{l,k} = ∑_{m ≠ l} Y_{m,k}`. -/
def hollowExchange {K : ℕ} (Y : Fin 2 → Fin K → ℝ) : Fin 2 → Fin K → ℝ :=
  fun l k => ∑ m : Fin 2, (if l ≠ m then (1 : ℝ) else 0) * Y m k

/-- Symmetric bilateral motor chord superposition `clipVal 0 1 (∑_{l : Fin 2} Y_{l,k})`. -/
def bilateralChordCombine {K : ℕ} (Y : Fin 2 → Fin K → ℝ) : Fin K → ℝ :=
  fun k => clipVal 0 1 (∑ l : Fin 2, Y l k)

/-- `2D` limb-contracted Hebbian/Oja outer sum `(E^T @ Act)_{k,a} = ∑_{l : Fin 2} E_{l,k} * Act_{l,a}`. -/
def bilateralFiberOuterSum {K A : ℕ} (E : Fin 2 → Fin K → ℝ) (Act : Fin 2 → Fin A → ℝ) : Fin K → Fin A → ℝ :=
  fun k a => ∑ l : Fin 2, E l k * Act l a

/-- **`$S_2 \times S_K$` Hollow-Exchange Partner Coupling & Bilateral Chord Superposition (`D4`, `S20`):**
1. Hollow partner-exchange coupling `J_off = [[0, 1], [1, 0]]` commutes (`0` residual) with every
   limb swap `σ_L ∈ S_2` and motor channel permutation `σ_K ∈ S_K` (`0` primary-vs-secondary limb privilege);
2. Bilateral chord superposition `clipVal 0 1 (∑_l Y_{l,k})` lies in `[0, 1]^K`;
3. Superposition is strictly invariant under limb swap `σ_L ∈ S_2` and equivariant under `σ_K ∈ S_K`. -/
theorem permBilateral_hollowExchange_and_chordCombine_equivariant
    {K : ℕ} (σ_L : Equiv.Perm (Fin 2)) (σ_K : Equiv.Perm (Fin K))
    (Y : Fin 2 → Fin K → ℝ) :
    hollowExchange (permMat σ_L σ_K Y) = permMat σ_L σ_K (hollowExchange Y) ∧
      (∀ k, 0 ≤ bilateralChordCombine Y k ∧ bilateralChordCombine Y k ≤ 1) ∧
      bilateralChordCombine (permMat σ_L σ_K Y) = permVec σ_K (bilateralChordCombine Y) := by
  refine ⟨?_, ?_, ?_⟩
  · funext l k
    unfold hollowExchange permMat
    dsimp only
    have hcomp :=
      Equiv.sum_comp σ_L.symm (fun m' : Fin 2 => (if σ_L.symm l ≠ m' then (1 : ℝ) else 0) * Y m' (σ_K.symm k))
    rw [← hcomp]
    refine Finset.sum_congr rfl ?_
    intro m _
    have hne : (σ_L.symm l ≠ σ_L.symm m) ↔ (l ≠ m) := not_congr σ_L.symm.injective.eq_iff
    simp only [hne]
  · intro k
    exact clipVal_mem_Icc 0 1 _ (by norm_num)
  · funext k
    unfold bilateralChordCombine permMat permVec
    rw [Equiv.sum_comp σ_L.symm (fun l : Fin 2 => Y l (σ_K.symm k))]

/-- **Limb-Contracted `2D` Spinal Oja Invariance & Zero Cross-Limb Parasitism (`S6`, `S20`):**
1. Contracting limb axis `0` via `∑_{l : Fin 2} E_{l,k} * Act_{l,a}` (`E^T @ Act`) is strictly invariant
   under every limb permutation `σ_L ∈ S_2` (`both limbs train one shared W_dec symmetrically`);
2. When Limb `0` executes causal cortical action `a0` (`Act 0 a0 ≠ 0, Act 1 a0 = 0`) while Limb `1`
   fires an unrelated exploratory muscle twitch `k0` (`E 0 k0 = 0, E 1 k0 ≠ 0`), the limb-contracted
   update on `(k0, a0)` is identically `0`, whereas a pooled sum `(∑_l E_l) ⊗ (∑_l Act_l)` suffers
   non-zero cross-limb parasitism `E 1 k0 * Act 0 a0 ≠ 0`. -/
theorem bilateralFiberOja_limbSpecific_zero_crossTalk
    {K A : ℕ} (σ_L : Equiv.Perm (Fin 2))
    (E : Fin 2 → Fin K → ℝ) (Act : Fin 2 → Fin A → ℝ)
    (k0 : Fin K) (a0 : Fin A)
    (hE0 : E 0 k0 = 0) (hE1 : E 1 k0 ≠ 0)
    (hA0 : Act 0 a0 ≠ 0) (hA1 : Act 1 a0 = 0) :
    (∀ k a,
      bilateralFiberOuterSum (fun l i => E (σ_L l) i) (fun l j => Act (σ_L l) j) k a =
        bilateralFiberOuterSum E Act k a) ∧
      bilateralFiberOuterSum E Act k0 a0 = 0 ∧
      (∑ l : Fin 2, E l k0) * (∑ l : Fin 2, Act l a0) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k a
    unfold bilateralFiberOuterSum
    exact Equiv.sum_comp σ_L (fun l : Fin 2 => E l k * Act l a)
  · unfold bilateralFiberOuterSum
    rw [Fin.sum_univ_two, hE0, hA1]
    ring
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, hE0, hA1]
    simp only [zero_add, add_zero]
    exact mul_ne_zero hE1 hA0

/-! ## 21. `$S_{K_{\mathrm{sat}}}$`-Equivariant Specialist-Pool Fiber, Leading-Fiber 3D `matmul` & Per-Unit Specialist Diversity (`S21`, Stage 5 De-Enumeration) -/

/-- Permute the leading specialist-unit fiber axis `0` of a rank-3 weight tensor `W : Fin F → Fin R → Fin K → ℝ`. -/
def permFiber3 {F R K : ℕ} (σ : Equiv.Perm (Fin F)) (W : Fin F → Fin R → Fin K → ℝ) :
    Fin F → Fin R → Fin K → ℝ :=
  fun f r k => W (σ.symm f) r k

/-- Leading-fiber batched matrix-vector product `(W ·_F u)_{f,r} = ∑_{k : Fin K} W_{f,r,k} * u_{f,k}`. -/
def batchedFiberMatVec {F R K : ℕ} (W : Fin F → Fin R → Fin K → ℝ) (u : Fin F → Fin K → ℝ) :
    Fin F → Fin R → ℝ :=
  fun f r => ∑ k : Fin K, W f r k * u f k

/-- Commutative `S_F`-invariant specialist-pool cortical readout
`clipVal (-1) 1 ((2 / F) * ∑_{f : Fin F} α_f * clipVal (-1) 1 (∑_{s : Fin S} W_chart_{s,j} * H_{f,s}))`. -/
noncomputable def satFiberReadout {F S L : ℕ}
    (α : Fin F → ℝ) (W_chart : Fin S → Fin L → ℝ) (H : Fin F → Fin S → ℝ) : Fin L → ℝ :=
  fun j =>
    clipVal (-1) 1
      (((2 : ℝ) / F) *
        ∑ f : Fin F, α f * clipVal (-1) 1 (∑ s : Fin S, W_chart s j * H f s))

/-- **Leading-Fiber Batched `matmul` Equivariance, `S_{K_{\mathrm{sat}}}`-Invariant Specialist Readout & `0.0` Birth Perturbation (`D4`, `P6`, `S21`):**
1. Leading-fiber batched `matmul` commutes (`0` residual) with every specialist-unit permutation `σ_F ∈ S_F`;
2. Specialist-pool cortical readout `satFiberReadout` lies in `[-1, 1]^L`, is strictly invariant under `σ_F ∈ S_F`,
   and is equivariant under cortical sensory permutation `σ_L ∈ S_L`;
3. At birth (`α = 0`), `satFiberReadout` vanishes identically (`= 0`, `P6` zero birth savant perturbation) regardless
   of pretrained specialist core weights `H`. -/
theorem permFiber_batchedMatMul_and_satSpecialistPool_equivariant
    {F R K S L : ℕ} (σ_F : Equiv.Perm (Fin F)) (σ_L : Equiv.Perm (Fin L))
    (W : Fin F → Fin R → Fin K → ℝ) (u : Fin F → Fin K → ℝ)
    (α : Fin F → ℝ) (W_chart : Fin S → Fin L → ℝ) (H : Fin F → Fin S → ℝ) :
    batchedFiberMatVec (permFiber3 σ_F W) (permFiber σ_F u) =
        permFiber σ_F (batchedFiberMatVec W u) ∧
      (∀ j, -1 ≤ satFiberReadout α W_chart H j ∧ satFiberReadout α W_chart H j ≤ 1) ∧
      satFiberReadout (permVec σ_F α) (fun s j => W_chart s (σ_L.symm j)) (permFiber σ_F H) =
        permVec σ_L (satFiberReadout α W_chart H) ∧
      satFiberReadout (fun _ => 0) W_chart H = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext f r
    rfl
  · intro j
    exact clipVal_mem_Icc (-1) 1 _ (by norm_num)
  · funext j
    unfold satFiberReadout permVec permFiber
    have hsum :
        (∑ f : Fin F,
            α (σ_F.symm f) *
              clipVal (-1) 1 (∑ s : Fin S, W_chart s (σ_L.symm j) * H (σ_F.symm f) s)) =
          ∑ f : Fin F,
            α f * clipVal (-1) 1 (∑ s : Fin S, W_chart s (σ_L.symm j) * H f s) :=
      Equiv.sum_comp σ_F.symm
        (fun f : Fin F => α f * clipVal (-1) 1 (∑ s : Fin S, W_chart s (σ_L.symm j) * H f s))
    rw [hsum]
  · funext j
    unfold satFiberReadout
    simp only [zero_mul, Finset.sum_const_zero, mul_zero]
    unfold clipVal
    norm_num

/-- **Per-Unit Rank-3 Specialist Diversity vs. Shared-Core Rank-1 Ray Collapse (`ORGANISM_DESIGN_S204 §(vi)`, `P6`, `S21`):**
1. If all `F` units collapsed onto a single shared 2D core `W_shared : Fin S → Fin K → ℝ` (`W_shared_fiber f = W_shared`),
   then on any common query-key activation `m0 : Fin K → ℝ`, the `α`-weighted multi-unit sum
   `∑_f α_f * (W_shared · m0)` collapses onto a **1D ray** `(∑_f α_f) • (W_shared · m0)` — incapable of spanning
   two linearly independent inference directions as recruitment weights `α : Fin F → ℝ` vary;
2. By contrast, a rank-3 per-unit specialist fiber `W_spec : Fin 2 → Fin 2 → Fin K → ℝ` where Unit `0` projects `m0`
   onto axis `(1, 0)` and Unit `1` projects `m0` onto orthogonal axis `(0, 1)` spans **every** 2D target `(c0, c1) ∈ ℝ²`
   simply by recruiting `α = (c0, c1)`. -/
theorem satSpecialistDiversity_spans_independent_axes_vs_sharedCore_rankOne_collapse
    {F S K : ℕ} (W_shared : Fin S → Fin K → ℝ)
    (W_spec : Fin 2 → Fin 2 → Fin K → ℝ) (m0 : Fin K → ℝ) (α : Fin F → ℝ) (c0 c1 : ℝ)
    (h00 : (∑ k : Fin K, W_spec 0 0 k * m0 k) = 1)
    (h01 : (∑ k : Fin K, W_spec 0 1 k * m0 k) = 0)
    (h10 : (∑ k : Fin K, W_spec 1 0 k * m0 k) = 0)
    (h11 : (∑ k : Fin K, W_spec 1 1 k * m0 k) = 1) :
    (∀ s : Fin S,
      (∑ f : Fin F, α f * (∑ k : Fin K, W_shared s k * m0 k)) =
        (∑ f : Fin F, α f) * (∑ k : Fin K, W_shared s k * m0 k)) ∧
      (let α2 : Fin 2 → ℝ := fun f => if f = 0 then c0 else c1
       (∑ f : Fin 2, α2 f * (∑ k : Fin K, W_spec f 0 k * m0 k)) = c0 ∧
         (∑ f : Fin 2, α2 f * (∑ k : Fin K, W_spec f 1 k * m0 k)) = c1) := by
  constructor
  · intro s
    rw [← Finset.sum_mul]
  · dsimp only
    constructor
    · rw [Fin.sum_univ_two, h00, h10]
      simp
    · rw [Fin.sum_univ_two, h01, h11]
      simp

/-! ## 22. Persistent `1:1` Coupled Perceptual Pool, Top-Down Priming & Dynamic Phantom Docking (`S22`, Stage U1 Unification) -/

/-- Smooth `M1`-native `1:1` coincidence gate `clipVal 0 1 (4 * reluVal (ext * int))`:
fires (`= 1`) when external and internal perceptual coordinates co-activate with aligned sign (`|a| ≥ 1/2`),
and vanishes (`= 0`) whenever either side is `0` or opposite in sign. -/
def perceptCoincGate (ext int : ℝ) : ℝ :=
  clipVal 0 1 (4 * reluVal (ext * int))

/-- `Expected` channel of a `1:1` Coupled Perception Net (`Both`: aligned external & internal fire together). -/
def perceptExpected (ext int : ℝ) : ℝ :=
  perceptCoincGate ext int * ext

/-- `Surprise` channel of a `1:1` Coupled Perception Net (`External \ Expected`: unpredicted external excess). -/
def perceptSurprise (ext int : ℝ) : ℝ :=
  clipVal (-1) 1 (ext - perceptExpected ext int)

/-- `Imagined` channel of a `1:1` Coupled Perception Net (`Internal \ Expected`: unconfirmed internal excess,
retaining `100%` full-vividness amplitude `= int` whenever `ext = 0` without needing a boolean `is_imagined` flag). -/
def perceptImagined (ext int : ℝ) : ℝ :=
  clipVal (-1) 1 (int - perceptExpected ext int)

/-- Evocative downstream cascade `clipVal (-1) 1 (ext + (3 / 4) * perceptImagined ext int)`:
drives visceral, autonomic, and motor priming even when `ext = 0` (*"imagining bugs crawling on skin"*). -/
noncomputable def perceptEvoked (ext int : ℝ) : ℝ :=
  clipVal (-1) 1 (ext + (3 / 4 : ℝ) * perceptImagined ext int)

/-- Top-down hair-trigger receptor priming `clipVal (-1) 1 (ext * (1 + (1 / 2) * clipVal 0 1 intAmp))`:
never hallucinates external input when `ext = 0`, while strictly amplifying weak real sensory contact
when paired internal imagery `intAmp > 0` is active. -/
noncomputable def perceptPrimedExt (ext intAmp : ℝ) : ℝ :=
  clipVal (-1) 1 (ext * (1 + (1 / 2 : ℝ) * clipVal 0 1 intAmp))

/-- **`1:1` Coupled Perceptual Pool `2×2` Coincidence, Full-Vividness Imagination, Top-Down Priming & `$S_P \times S_L$` Equivariance (`S22`, Stage U1):**
1. `Surprise`, `Imagined`, `Evoked`, and `PrimedExt` all lie strictly inside `[-1, 1]`;
2. **Internal Only (`ext = 0`, `int ∈ [-1, 1]`):** `Expected = 0`, `Surprise = 0`, **`Imagined = int`** (`100%` full vividness),
   and **`Evoked = (3 / 4) * int`** (visceral/motor cascade fires when `int ≠ 0` while `Expected = 0` preserves reality monitoring);
3. **External Only (`int = 0`, `ext ∈ [-1, 1]`):** `Expected = 0`, **`Surprise = ext`**, `Imagined = 0`;
4. **Both Aligned (`ext = int = a` with `1/2 ≤ |a| ≤ 1`):** **`Expected = a`**, `Surprise = 0`, `Imagined = 0`;
5. **Top-Down Hair-Trigger Priming (*"Crawling Bugs"*):** `perceptPrimedExt 0 intAmp = 0` (`0` fake external hallucination),
   whereas for `0 < ext0 ≤ 1 / 2` and `0 < intAmp ≤ 1`, `ext0 < perceptPrimedExt ext0 intAmp`;
6. **Exact `$S_P \times S_L$` Equivariance (`D4` `percept_perm × sensory_perm`):** `Expected`, `Surprise`, `Imagined`, and `Evoked`
   commute (`0` residual) with arbitrary chart and feature permutations. -/
theorem coupledPerceptPool_coincidence_vividImagery_priming_and_equivariant
    {P L : ℕ} (σ_P : Equiv.Perm (Fin P)) (σ_L : Equiv.Perm (Fin L))
    (ext int : Fin P → Fin L → ℝ)
    (int0 ext0 a intAmp : ℝ)
    (hint0 : -1 ≤ int0 ∧ int0 ≤ 1)
    (hext0_box : -1 ≤ ext0 ∧ ext0 ≤ 1)
    (ha : (1 / 2 : ℝ) ≤ |a| ∧ |a| ≤ 1)
    (hext_weak : 0 < ext0 ∧ ext0 ≤ (1 / 2 : ℝ))
    (hamp_pos : 0 < intAmp ∧ intAmp ≤ 1) :
    (∀ p j,
      -1 ≤ perceptSurprise (ext p j) (int p j) ∧ perceptSurprise (ext p j) (int p j) ≤ 1 ∧
      -1 ≤ perceptImagined (ext p j) (int p j) ∧ perceptImagined (ext p j) (int p j) ≤ 1 ∧
      -1 ≤ perceptEvoked (ext p j) (int p j) ∧ perceptEvoked (ext p j) (int p j) ≤ 1) ∧
    (perceptExpected 0 int0 = 0 ∧
      perceptSurprise 0 int0 = 0 ∧
      perceptImagined 0 int0 = int0 ∧
      perceptEvoked 0 int0 = (3 / 4 : ℝ) * int0) ∧
    (perceptExpected ext0 0 = 0 ∧
      perceptSurprise ext0 0 = ext0 ∧
      perceptImagined ext0 0 = 0) ∧
    (perceptExpected a a = a ∧
      perceptSurprise a a = 0 ∧
      perceptImagined a a = 0) ∧
    (perceptPrimedExt 0 intAmp = 0 ∧ ext0 < perceptPrimedExt ext0 intAmp) ∧
    ((fun p j => perceptExpected (permMat σ_P σ_L ext p j) (permMat σ_P σ_L int p j)) =
        permMat σ_P σ_L (fun p j => perceptExpected (ext p j) (int p j)) ∧
      (fun p j => perceptSurprise (permMat σ_P σ_L ext p j) (permMat σ_P σ_L int p j)) =
        permMat σ_P σ_L (fun p j => perceptSurprise (ext p j) (int p j)) ∧
      (fun p j => perceptImagined (permMat σ_P σ_L ext p j) (permMat σ_P σ_L int p j)) =
        permMat σ_P σ_L (fun p j => perceptImagined (ext p j) (int p j))) := by
  have hclip_id : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → clipVal (-1) 1 z = z := by
    intro z hlo hhi
    unfold clipVal
    rw [max_eq_left hlo, min_eq_left hhi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p j
    obtain ⟨hs1, hs2⟩ := clipVal_mem_Icc (-1) 1 (ext p j - perceptExpected (ext p j) (int p j)) (by norm_num)
    obtain ⟨hi1, hi2⟩ := clipVal_mem_Icc (-1) 1 (int p j - perceptExpected (ext p j) (int p j)) (by norm_num)
    obtain ⟨he1, he2⟩ := clipVal_mem_Icc (-1) 1 (ext p j + (3 / 4 : ℝ) * perceptImagined (ext p j) (int p j)) (by norm_num)
    exact ⟨hs1, hs2, hi1, hi2, he1, he2⟩
  · have hexp0 : perceptExpected 0 int0 = 0 := by
      unfold perceptExpected
      ring
    have hsurp0 : perceptSurprise 0 int0 = 0 := by
      unfold perceptSurprise
      rw [hexp0, sub_zero]
      exact hclip_id 0 (by norm_num) (by norm_num)
    have himag0 : perceptImagined 0 int0 = int0 := by
      unfold perceptImagined
      rw [hexp0, sub_zero]
      exact hclip_id int0 hint0.1 hint0.2
    have hevok0 : perceptEvoked 0 int0 = (3 / 4 : ℝ) * int0 := by
      unfold perceptEvoked
      rw [himag0, zero_add]
      exact hclip_id ((3 / 4 : ℝ) * int0) (by linarith [hint0.1]) (by linarith [hint0.2])
    exact ⟨hexp0, hsurp0, himag0, hevok0⟩
  · have hgate0 : perceptCoincGate ext0 0 = 0 := by
      unfold perceptCoincGate reluVal clipVal
      simp
    have hexp1 : perceptExpected ext0 0 = 0 := by
      unfold perceptExpected
      rw [hgate0, zero_mul]
    have hsurp1 : perceptSurprise ext0 0 = ext0 := by
      unfold perceptSurprise
      rw [hexp1, sub_zero]
      exact hclip_id ext0 hext0_box.1 hext0_box.2
    have himag1 : perceptImagined ext0 0 = 0 := by
      unfold perceptImagined
      rw [hexp1, sub_zero]
      exact hclip_id 0 (by norm_num) (by norm_num)
    exact ⟨hexp1, hsurp1, himag1⟩
  · have ha_sq : (1 / 4 : ℝ) ≤ a * a := by
      have habs_sq : |a| * |a| = a * a := abs_mul_abs_self a
      nlinarith [ha.1, habs_sq]
    have hgate_a : perceptCoincGate a a = 1 := by
      unfold perceptCoincGate reluVal clipVal
      have hpos : (0 : ℝ) ≤ a * a := by linarith
      rw [max_eq_left hpos]
      have hge1 : (1 : ℝ) ≤ 4 * (a * a) := by linarith
      have hge0 : (0 : ℝ) ≤ 4 * (a * a) := by linarith
      rw [max_eq_left hge0, min_eq_right hge1]
    have hexp_a : perceptExpected a a = a := by
      unfold perceptExpected
      rw [hgate_a, one_mul]
    have hsurp_a : perceptSurprise a a = 0 := by
      unfold perceptSurprise
      rw [hexp_a, sub_self]
      exact hclip_id 0 (by norm_num) (by norm_num)
    have himag_a : perceptImagined a a = 0 := by
      unfold perceptImagined
      rw [hexp_a, sub_self]
      exact hclip_id 0 (by norm_num) (by norm_num)
    exact ⟨hexp_a, hsurp_a, himag_a⟩
  · constructor
    · unfold perceptPrimedExt
      rw [zero_mul]
      exact hclip_id 0 (by norm_num) (by norm_num)
    · unfold perceptPrimedExt
      have hcamp : clipVal 0 1 intAmp = intAmp := by
        unfold clipVal
        rw [max_eq_left (le_of_lt hamp_pos.1), min_eq_left hamp_pos.2]
      rw [hcamp]
      have hval_box1 : (-1 : ℝ) ≤ ext0 * (1 + (1 / 2 : ℝ) * intAmp) := by
        nlinarith [hext_weak.1, hamp_pos.1]
      have hval_box2 : ext0 * (1 + (1 / 2 : ℝ) * intAmp) ≤ 1 := by
        nlinarith [hext_weak.1, hext_weak.2, hamp_pos.2]
      rw [hclip_id _ hval_box1 hval_box2]
      nlinarith [hext_weak.1, hamp_pos.1]
  · exact ⟨rfl, rfl, rfl⟩

/-- **Dynamic Phantom Docking (`Cochlear Implant / Bionic Limb Restoration`) & Uncorrelated Novel-Sense Open-Chart Protection (`S22`, Stage U1):**
1. When a veteran internal phantom chart `x_phan : Fin L → ℝ` (`‖x_phan‖² > 0`, retained permanently across organ loss)
   fires top-down alongside scrambled prosthetic sensory input `s_prost : Fin D → ℝ` (`‖s_prost‖² > 0`), one associative
   phantom-magnet docking step `dW_restored j k = η * (x_phan j * s_prost k)` produces strictly positive alignment
   `⟨(dW_restored · s_prost), x_phan⟩ = η * ‖x_phan‖² * ‖s_prost‖² > 0`, whereas a newborn lacking the internal chart
   (`x_phan_newborn = 0`) has `0` top-down docking drive;
2. When a genuinely novel sense produces cortical projection `c_novel : Fin L → ℝ` orthogonal to `x_phan`
   (`∑_j x_phan j * c_novel j = 0`), its phantom-magnet pull onto the veteran chart vanishes identically (`= 0`),
   leaving the veteran chart uncorrupted while competitive chart allocation recruits an open perceptual chart. -/
theorem phantomDocking_topDownMagnet_accelerates_restoration_and_freshChart_recruits
    {L D : ℕ} (η : ℝ) (hη : 0 < η)
    (x_phan c_novel : Fin L → ℝ) (s_prost : Fin D → ℝ)
    (hx : 0 < ∑ j : Fin L, x_phan j * x_phan j)
    (hs : 0 < ∑ k : Fin D, s_prost k * s_prost k)
    (horth : (∑ j : Fin L, x_phan j * c_novel j) = 0) :
    (let dW_restored : Fin L → Fin D → ℝ := fun j k => η * (x_phan j * s_prost k)
     let dW_newborn : Fin L → Fin D → ℝ := fun _ _ => (0 : ℝ)
     (∑ j : Fin L, (∑ k : Fin D, dW_restored j k * s_prost k) * x_phan j) =
         η * (∑ j : Fin L, x_phan j * x_phan j) * (∑ k : Fin D, s_prost k * s_prost k) ∧
       0 < (∑ j : Fin L, (∑ k : Fin D, dW_restored j k * s_prost k) * x_phan j) ∧
       (∑ j : Fin L, (∑ k : Fin D, dW_newborn j k * s_prost k) * x_phan j) = 0 ∧
       (∑ j : Fin L, η * x_phan j * c_novel j) = 0) := by
  dsimp only
  have h_ident :
      (∑ j : Fin L, (∑ k : Fin D, η * (x_phan j * s_prost k) * s_prost k) * x_phan j) =
        η * (∑ j : Fin L, x_phan j * x_phan j) * (∑ k : Fin D, s_prost k * s_prost k) := by
    have h1 :
        (∑ j : Fin L, (∑ k : Fin D, η * (x_phan j * s_prost k) * s_prost k) * x_phan j) =
          ∑ j : Fin L, (η * x_phan j * (∑ k : Fin D, s_prost k * s_prost k)) * x_phan j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have hk :
          (∑ k : Fin D, η * (x_phan j * s_prost k) * s_prost k) =
            (η * x_phan j) * ∑ k : Fin D, s_prost k * s_prost k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      rw [hk]
    rw [h1]
    have h2 :
        (∑ j : Fin L, (η * x_phan j * (∑ k : Fin D, s_prost k * s_prost k)) * x_phan j) =
          (η * (∑ k : Fin D, s_prost k * s_prost k)) * ∑ j : Fin L, x_phan j * x_phan j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [h2]
    ring
  refine ⟨h_ident, ?_, ?_, ?_⟩
  · rw [h_ident]
    exact mul_pos (mul_pos hη hx) hs
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    have hk0 : (∑ k : Fin D, (0 : ℝ) * s_prost k) = 0 :=
      Finset.sum_eq_zero (fun k _ => zero_mul (s_prost k))
    rw [hk0, zero_mul]
  · have horth_eta :
        (∑ j : Fin L, η * x_phan j * c_novel j) = η * ∑ j : Fin L, x_phan j * c_novel j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [horth_eta, horth, mul_zero]

/-! ## 23. 6-Dimension Feeling Manifold, `1:1` Homeostatic Visceral Fibers & Non-Monotone Charted Valence Landscape (`S23`, Stage U2 Unification) -/

/-- Exact-rational 1D valence chart potential `w / (1 + κ * (x - μ)²)` (`D1` positive-floor denominator `≥ 1` for `κ ≥ 0`). -/
noncomputable def rationalValenceChart1D (w κ μ x : ℝ) : ℝ :=
  w / (1 + κ * (x - μ) ^ 2)

/-- Exact analytical desire gradient `(2 * κ * w * (μ - x)) / (1 + κ * (x - μ)²)²` of `rationalValenceChart1D`. -/
noncomputable def rationalValenceGrad1D (w κ μ x : ℝ) : ℝ :=
  (2 * κ * w * (μ - x)) / (1 + κ * (x - μ) ^ 2) ^ 2

/-- Multi-chart `M1`-native exact-rational valence potential `Φ_val(w, κ, μ, v) = ∑_c w_c / (1 + κ_c ∑_d (v_d - μ_{c,d})²)`
over `C` unlabeled valence charts (`vchart_perm`) and `D` feeling coordinates (`v_aff`). -/
noncomputable def rationalChartValencePotential {C D : ℕ}
    (w κ : Fin C → ℝ) (μ : Fin C → Fin D → ℝ) (v : Fin D → ℝ) : ℝ :=
  ∑ c : Fin C, w c / (1 + κ c * ∑ d : Fin D, (v d - μ c d) ^ 2)

/-- Multi-chart exact desire gradient `(∇_v Φ_val)_d = ∑_c 2 κ_c w_c (μ_{c,d} - v_d) / (1 + κ_c ∑_j (v_j - μ_{c,j})²)²`. -/
noncomputable def rationalChartValenceGrad {C D : ℕ}
    (w κ : Fin C → ℝ) (μ : Fin C → Fin D → ℝ) (v : Fin D → ℝ) : Fin D → ℝ :=
  fun d =>
    ∑ c : Fin C,
      (2 * κ c * w c * (μ c d - v d)) / (1 + κ c * ∑ j : Fin D, (v j - μ c j) ^ 2) ^ 2

/-- **Non-Monotone Charted Valence Landscape: Comfort Windows, `"Good Up to a Point"` Satiety Roll-Off, Repulsive Anti-Windows & `$S_C \times S_D$` Equivariance (`S23`, Stage U2):**
1. **Strict Positive-Floor Denominator (`D1`):** `1 ≤ 1 + κ_c ∑_d (v_d - μ_{c,d})²` for every chart `c` with `κ_c ≥ 0`;
2. **Exact `$S_C \times S_D$` Equivariance (`D4` `vchart_perm`):** `rationalChartValencePotential` is strictly invariant under
   chart permutations `σ_C ∈ S_C` and coordinate permutations `σ_D ∈ S_D`, while `rationalChartValenceGrad` is `S_C`-invariant
   and `S_D`-equivariant;
3. **Comfort Window & `"Good Up to a Point"` Satiety Roll-Off (`w0 > 0, κ0 > 0`):** Attains strict global peak `w0` at `x = μ0`,
   pulls upward (`∇Φ > 0`) when deprived (`v_lo < μ0`), vanishes identically (`∇Φ = 0`) at the comfort peak (`x = μ0`),
   and reverses negative (`∇Φ < 0`) when over-stuffed / over-stimulated above the peak (`μ0 < v_hi`);
4. **Repulsive Anti-Window `"Hit Anywhere *But* the Window"` (`w1 < 0, κ1 > 0`):** Attains strict global minimum `w1 < 0` at `x = μ1`
   and pushes outward away from `μ1` on **both** sides (`∇Φ < 0` for `v_lo1 < μ1` and `∇Φ > 0` for `μ1 < v_hi1`). -/
theorem rationalChartValence_windows_satietyRollOff_antiWindow_and_equivariant
    {C D : ℕ} (σ_C : Equiv.Perm (Fin C)) (σ_D : Equiv.Perm (Fin D))
    (w κ : Fin C → ℝ) (μ : Fin C → Fin D → ℝ) (v : Fin D → ℝ)
    (hκ : ∀ c, 0 ≤ κ c)
    (w0 κ0 μ0 v_lo v_hi w1 κ1 μ1 v_lo1 v_hi1 : ℝ)
    (hw0 : 0 < w0) (hκ0 : 0 < κ0) (hlo : v_lo < μ0) (hhi : μ0 < v_hi)
    (hw1 : w1 < 0) (hκ1 : 0 < κ1) (hlo1 : v_lo1 < μ1) (hhi1 : μ1 < v_hi1) :
    (∀ c, 1 ≤ 1 + κ c * ∑ d : Fin D, (v d - μ c d) ^ 2) ∧
      rationalChartValencePotential (permVec σ_C w) (permVec σ_C κ) (permMat σ_C σ_D μ) (permVec σ_D v) =
        rationalChartValencePotential w κ μ v ∧
      rationalChartValenceGrad (permVec σ_C w) (permVec σ_C κ) (permMat σ_C σ_D μ) (permVec σ_D v) =
        permVec σ_D (rationalChartValenceGrad w κ μ v) ∧
      (rationalValenceChart1D w0 κ0 μ0 μ0 = w0 ∧
        rationalValenceChart1D w0 κ0 μ0 v_lo < w0 ∧
        rationalValenceChart1D w0 κ0 μ0 v_hi < w0 ∧
        0 < rationalValenceGrad1D w0 κ0 μ0 v_lo ∧
        rationalValenceGrad1D w0 κ0 μ0 μ0 = 0 ∧
        rationalValenceGrad1D w0 κ0 μ0 v_hi < 0) ∧
      (rationalValenceChart1D w1 κ1 μ1 μ1 = w1 ∧
        w1 < rationalValenceChart1D w1 κ1 μ1 v_lo1 ∧
        rationalValenceGrad1D w1 κ1 μ1 v_lo1 < 0 ∧
        0 < rationalValenceGrad1D w1 κ1 μ1 v_hi1) := by
  have hsq_sum :
      ∀ c : Fin C,
        (∑ d : Fin D, (v (σ_D.symm d) - μ (σ_C.symm c) (σ_D.symm d)) ^ 2) =
          ∑ d : Fin D, (v d - μ (σ_C.symm c) d) ^ 2 := fun c =>
    Equiv.sum_comp σ_D.symm (fun d : Fin D => (v d - μ (σ_C.symm c) d) ^ 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have hsum : 0 ≤ ∑ d : Fin D, (v d - μ c d) ^ 2 :=
      Finset.sum_nonneg (fun d _ => sq_nonneg _)
    linarith [mul_nonneg (hκ c) hsum]
  · unfold rationalChartValencePotential permVec permMat
    have h1 :
        (∑ c : Fin C,
            w (σ_C.symm c) / (1 + κ (σ_C.symm c) * ∑ d : Fin D, (v (σ_D.symm d) - μ (σ_C.symm c) (σ_D.symm d)) ^ 2)) =
          ∑ c : Fin C,
            w (σ_C.symm c) / (1 + κ (σ_C.symm c) * ∑ d : Fin D, (v d - μ (σ_C.symm c) d) ^ 2) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hsq_sum c]
    rw [h1]
    exact Equiv.sum_comp σ_C.symm (fun c : Fin C => w c / (1 + κ c * ∑ d : Fin D, (v d - μ c d) ^ 2))
  · funext d
    unfold rationalChartValenceGrad permVec permMat
    have h1 :
        (∑ c : Fin C,
            (2 * κ (σ_C.symm c) * w (σ_C.symm c) * (μ (σ_C.symm c) (σ_D.symm d) - v (σ_D.symm d))) /
              (1 + κ (σ_C.symm c) * ∑ j : Fin D, (v (σ_D.symm j) - μ (σ_C.symm c) (σ_D.symm j)) ^ 2) ^ 2) =
          ∑ c : Fin C,
            (2 * κ (σ_C.symm c) * w (σ_C.symm c) * (μ (σ_C.symm c) (σ_D.symm d) - v (σ_D.symm d))) /
              (1 + κ (σ_C.symm c) * ∑ j : Fin D, (v j - μ (σ_C.symm c) j) ^ 2) ^ 2 := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hsq_sum c]
    rw [h1]
    exact Equiv.sum_comp σ_C.symm
      (fun c : Fin C =>
        (2 * κ c * w c * (μ c (σ_D.symm d) - v (σ_D.symm d))) /
          (1 + κ c * ∑ j : Fin D, (v j - μ c j) ^ 2) ^ 2)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold rationalValenceChart1D
      simp
    · unfold rationalValenceChart1D
      have hsq : 0 < (v_lo - μ0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hlo))
      have hden : 1 < 1 + κ0 * (v_lo - μ0) ^ 2 := by linarith [mul_pos hκ0 hsq]
      exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    · unfold rationalValenceChart1D
      have hsq : 0 < (v_hi - μ0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hhi))
      have hden : 1 < 1 + κ0 * (v_hi - μ0) ^ 2 := by linarith [mul_pos hκ0 hsq]
      exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    · unfold rationalValenceGrad1D
      have hnum : 0 < 2 * κ0 * w0 * (μ0 - v_lo) :=
        mul_pos (mul_pos (by linarith) hw0) (by linarith)
      have hden : 0 < (1 + κ0 * (v_lo - μ0) ^ 2) ^ 2 :=
        sq_pos_of_pos (by linarith [mul_nonneg (le_of_lt hκ0) (sq_nonneg (v_lo - μ0))])
      exact div_pos hnum hden
    · unfold rationalValenceGrad1D
      simp
    · unfold rationalValenceGrad1D
      have hnum : 2 * κ0 * w0 * (μ0 - v_hi) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) hw0) (by linarith)
      have hden : 0 < (1 + κ0 * (v_hi - μ0) ^ 2) ^ 2 :=
        sq_pos_of_pos (by linarith [mul_nonneg (le_of_lt hκ0) (sq_nonneg (v_hi - μ0))])
      exact div_neg_of_neg_of_pos hnum hden
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold rationalValenceChart1D
      simp
    · unfold rationalValenceChart1D
      have hsq : 0 < (v_lo1 - μ1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hlo1))
      have hden : 1 < 1 + κ1 * (v_lo1 - μ1) ^ 2 := by linarith [mul_pos hκ1 hsq]
      exact (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
    · unfold rationalValenceGrad1D
      have hkw : 2 * κ1 * w1 < 0 := mul_neg_of_pos_of_neg (by linarith) hw1
      have hnum : 2 * κ1 * w1 * (μ1 - v_lo1) < 0 := mul_neg_of_neg_of_pos hkw (by linarith)
      have hden : 0 < (1 + κ1 * (v_lo1 - μ1) ^ 2) ^ 2 :=
        sq_pos_of_pos (by linarith [mul_nonneg (le_of_lt hκ1) (sq_nonneg (v_lo1 - μ1))])
      exact div_neg_of_neg_of_pos hnum hden
    · unfold rationalValenceGrad1D
      have hkw : 2 * κ1 * w1 < 0 := mul_neg_of_pos_of_neg (by linarith) hw1
      have hnum : 0 < 2 * κ1 * w1 * (μ1 - v_hi1) := mul_pos_of_neg_of_neg hkw (by linarith)
      have hden : 0 < (1 + κ1 * (v_hi1 - μ1) ^ 2) ^ 2 :=
        sq_pos_of_pos (by linarith [mul_nonneg (le_of_lt hκ1) (sq_nonneg (v_hi1 - μ1))])
      exact div_pos hnum hden

/-- **`1:1` Homeostatic Visceral Fiber `P2` Conservation & Automatic Comfort-Window Motivational Rotation (`S23`, Stage U2):**
1. Permuting the `1:1` homeostatic visceral fibers `Pay_bus, Loss_bus : Fin H → ℝ` by any `σ_H ∈ S_H` (`homeo_perm`)
   strictly conserves the somatic metabolic influx `∑_h pay_h` and trauma `∑_h loss_h` (`P2` zero energy fabrication);
2. When visceral viability sits inside its comfort window peak (`v_0 = μ_visc`) while Epistemic Flow / Motor Agency /
   Cognitive Offloading sits below its thriving window (`v_flow < μ_flow`, `w_flow > 0, κ_flow > 0`), visceral gradient
   competition vanishes identically (`rationalValenceGrad1D w_visc κ_visc μ_visc μ_visc = 0`) while the flow/agency/offload
   chart exerts full, un-handicapped positive desire gradient (`0 < rationalValenceGrad1D w_flow κ_flow μ_flow v_flow`) —
   retiring the `1/8` scalar curiosity squash without ever out-bidding hungry survival when `v_0 < μ_visc`. -/
theorem feelingManifold_comfortWindow_rotates_desire_to_flow_agency_and_offload
    {H : ℕ} (σ_H : Equiv.Perm (Fin H)) (pay_f loss_f : Fin H → ℝ)
    (w_visc κ_visc μ_visc w_flow κ_flow μ_flow v_flow : ℝ)
    (hw_f : 0 < w_flow) (hκ_f : 0 < κ_flow) (hv_f : v_flow < μ_flow) :
    (∑ h : Fin H, permVec σ_H pay_f h = ∑ h : Fin H, pay_f h) ∧
      (∑ h : Fin H, permVec σ_H loss_f h = ∑ h : Fin H, loss_f h) ∧
      rationalValenceGrad1D w_visc κ_visc μ_visc μ_visc = 0 ∧
      0 < rationalValenceGrad1D w_flow κ_flow μ_flow v_flow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold permVec
    exact Equiv.sum_comp σ_H.symm pay_f
  · unfold permVec
    exact Equiv.sum_comp σ_H.symm loss_f
  · unfold rationalValenceGrad1D
    simp
  · unfold rationalValenceGrad1D
    have hnum : 0 < 2 * κ_flow * w_flow * (μ_flow - v_flow) :=
      mul_pos (mul_pos (by linarith) hw_f) (by linarith)
    have hden : 0 < (1 + κ_flow * (v_flow - μ_flow) ^ 2) ^ 2 :=
      sq_pos_of_pos (by linarith [mul_nonneg (le_of_lt hκ_f) (sq_nonneg (v_flow - μ_flow))])
    exact div_pos hnum hden

/-! ## 24. Complete Sensory & Syntactic Language De-Scaffolding: Cross-Modal Chart Overlap & Single-Manifold Tangent Flow (`S24`, Stage U3 Unification) -/

/-- Associative cross-modal encoder alignment step `(W' i j = W i j + η * x_ref i * s_aud j)` gluing an arbitrary
peripheral channel `s_aud : Fin A → ℝ` directly onto the shared cortical referent neighborhood `x_ref : Fin L → ℝ`
without any dedicated `comm_bus` port or `W_lex` dictionary matrix. -/
noncomputable def crossModalEncoderStep {L A : ℕ}
    (W : Fin L → Fin A → ℝ) (η : ℝ) (x_ref : Fin L → ℝ) (s_aud : Fin A → ℝ) : Fin L → Fin A → ℝ :=
  fun i j => W i j + η * x_ref i * s_aud j

/-- Peripheral-to-cortical linear chart projection `(c * ∑_j W_{i,j} s_j)` into the unified `[d_lat]` manifold. -/
noncomputable def crossModalReadout {L A : ℕ}
    (c : ℝ) (W : Fin L → Fin A → ℝ) (s_aud : Fin A → ℝ) : Fin L → ℝ :=
  fun i => c * ∑ j : Fin A, W i j * s_aud j

/-- **Cross-Modal Chart Overlap Grounds Meaning Without a Lexicon & Commutes With `$S_L \times S_A$` (`S24`, Stage U3):**
1. **Exact `$S_L \times S_A$` Equivariance (`D4`):** Both `crossModalEncoderStep` and `crossModalReadout` commute
   identically with arbitrary cortical permutations `σ_L ∈ S_L` and peripheral receptor permutations `σ_A ∈ S_A`;
2. **Direct Referential Grounding (Zero `W_lex` / `comm_bus`):** Starting from `W = 0`, co-occurrence of any non-zero
   cortical referent `x_ref` (`∃ i, x_ref i ≠ 0`) and non-zero peripheral chord/glyph `s_aud` (`∃ j, s_aud j ≠ 0`)
   with `η > 0, c > 0` yields strictly positive cortical overlap `0 < ∑_i (crossModalReadout c W' s_aud)_i * x_ref_i`,
   while any orthogonal distractor chord `s_orth` (`∑_j s_aud_j * s_orth_j = 0`) suffers exact zero crosstalk (`0`). -/
theorem crossModalChartOverlap_grounds_referent_without_lexicon_and_equivariant
    {L A : ℕ} (σ_L : Equiv.Perm (Fin L)) (σ_A : Equiv.Perm (Fin A))
    (W : Fin L → Fin A → ℝ) (η c : ℝ) (x_ref : Fin L → ℝ) (s_aud s_orth : Fin A → ℝ)
    (hη : 0 < η) (hc : 0 < c)
    (hx : ∃ i : Fin L, x_ref i ≠ 0) (hs : ∃ j : Fin A, s_aud j ≠ 0)
    (horth : ∑ j : Fin A, s_aud j * s_orth j = 0) :
    crossModalEncoderStep (permMat σ_L σ_A W) η (permVec σ_L x_ref) (permVec σ_A s_aud) =
        permMat σ_L σ_A (crossModalEncoderStep W η x_ref s_aud) ∧
      crossModalReadout c (permMat σ_L σ_A W) (permVec σ_A s_aud) =
        permVec σ_L (crossModalReadout c W s_aud) ∧
      0 < (∑ i : Fin L, crossModalReadout c (crossModalEncoderStep (fun _ _ => 0) η x_ref s_aud) s_aud i * x_ref i) ∧
      crossModalReadout c (crossModalEncoderStep (fun _ _ => 0) η x_ref s_aud) s_orth = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    unfold crossModalEncoderStep permMat permVec
    ring
  · funext i
    unfold crossModalReadout permMat permVec
    congr 1
    exact Equiv.sum_comp σ_A.symm (fun j : Fin A => W (σ_L.symm i) j * s_aud j)
  · rcases hx with ⟨i₀, hi₀⟩
    rcases hs with ⟨j₀, hj₀⟩
    have hx_pos : 0 < ∑ i : Fin L, x_ref i ^ 2 := by
      have h0 : 0 < x_ref i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      have hle : x_ref i₀ ^ 2 ≤ ∑ i : Fin L, x_ref i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (x_ref i)) (Finset.mem_univ i₀)
      linarith
    have hs_pos : 0 < ∑ j : Fin A, s_aud j ^ 2 := by
      have h0 : 0 < s_aud j₀ ^ 2 := sq_pos_of_ne_zero hj₀
      have hle : s_aud j₀ ^ 2 ≤ ∑ j : Fin A, s_aud j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (s_aud j)) (Finset.mem_univ j₀)
      linarith
    have hfactor :
        (∑ i : Fin L, crossModalReadout c (crossModalEncoderStep (fun _ _ => 0) η x_ref s_aud) s_aud i * x_ref i) =
          (c * η * ∑ j : Fin A, s_aud j ^ 2) * ∑ i : Fin L, x_ref i ^ 2 := by
      unfold crossModalReadout crossModalEncoderStep
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hinner :
          (∑ j : Fin A, (0 + η * x_ref i * s_aud j) * s_aud j) =
            (η * x_ref i) * ∑ j : Fin A, s_aud j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [hinner]
      ring
    rw [hfactor]
    exact mul_pos (mul_pos (mul_pos hc hη) hs_pos) hx_pos
  · funext i
    unfold crossModalReadout crossModalEncoderStep
    have hinner :
        (∑ j : Fin A, (0 + η * x_ref i * s_aud j) * s_orth j) =
          (η * x_ref i) * ∑ j : Fin A, s_aud j * s_orth j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hinner, horth, mul_zero, mul_zero]

/-- Single-manifold `(position + tangent transport)` working-memory capture candidate
`x_cur + α * (W_rel * x_prev) - β * x_prev` (zero `W_syn_rel`, zero word-boundary tokenizers). -/
noncomputable def manifoldTangentCapture {L : ℕ}
    (α β : ℝ) (W_rel : Fin L → Fin L → ℝ) (x_prev x_cur : Fin L → ℝ) : Fin L → ℝ :=
  fun i => x_cur i + α * (∑ j : Fin L, W_rel i j * x_prev j) - β * x_prev i

/-- Two-step `S_{B_wm}`-invariant working-memory sum after capturing initial state `x_A` followed by
chained transition `x_A → x_B` into a second working-memory chart. -/
noncomputable def twoStepManifoldSum {L : ℕ}
    (α β : ℝ) (W_rel : Fin L → Fin L → ℝ) (x_A x_B : Fin L → ℝ) : Fin L → ℝ :=
  fun i => x_A i + manifoldTangentCapture α β W_rel x_A x_B i

/-- **Single-Manifold Tangent Flow Separates Forward & Reversed Sequence/Curve Order & Commutes With `$S_L$` (`S24`, Stage U3):**
1. **Exact `$S_L$` Equivariance (`D4` `sensory_perm`):** `manifoldTangentCapture` commutes identically with all cortical
   coordinate permutations `σ_L ∈ S_L`;
2. **Exact Asymmetry Formula Across Learned `W_rel`:** Comparing `[x_A → x_B]` against time-reversed `[x_B → x_A]`
   yields `α * (W_rel x_A - W_rel x_B) - β * (x_A - x_B)`;
3. **First-Pass Bag-of-Words Breaking Even Before `W_rel` Consolidation (`W_rel = 0`):** Whenever `β ≠ 0` and
   `x_A i₀ ≠ x_B i₀`, `[x_A → x_B]` and `[x_B → x_A]` produce strictly distinct working-memory readouts
   (`-β * (x_A i₀ - x_B i₀) ≠ 0`, whereas bag-of-words sum `x_A + x_B` is `0`-difference). -/
theorem singleManifoldTangentFlow_separates_forward_and_reversed_order_and_equivariant
    {L : ℕ} (σ_L : Equiv.Perm (Fin L)) (α β : ℝ)
    (W_rel : Fin L → Fin L → ℝ) (x_A x_B : Fin L → ℝ)
    (i₀ : Fin L) (hβ : β ≠ 0) (hAB : x_A i₀ ≠ x_B i₀) :
    manifoldTangentCapture α β (permMat σ_L σ_L W_rel) (permVec σ_L x_A) (permVec σ_L x_B) =
        permVec σ_L (manifoldTangentCapture α β W_rel x_A x_B) ∧
      (∀ i : Fin L,
        twoStepManifoldSum α β W_rel x_A x_B i - twoStepManifoldSum α β W_rel x_B x_A i =
          α * ((∑ j : Fin L, W_rel i j * x_A j) - (∑ j : Fin L, W_rel i j * x_B j)) - β * (x_A i - x_B i)) ∧
      twoStepManifoldSum α β (fun _ _ => 0) x_A x_B i₀ - twoStepManifoldSum α β (fun _ _ => 0) x_B x_A i₀ =
        -β * (x_A i₀ - x_B i₀) ∧
      twoStepManifoldSum α β (fun _ _ => 0) x_A x_B i₀ ≠ twoStepManifoldSum α β (fun _ _ => 0) x_B x_A i₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    unfold manifoldTangentCapture permMat permVec
    have hsum :
        (∑ j : Fin L, W_rel (σ_L.symm i) (σ_L.symm j) * x_A (σ_L.symm j)) =
          ∑ j : Fin L, W_rel (σ_L.symm i) j * x_A j :=
      Equiv.sum_comp σ_L.symm (fun j : Fin L => W_rel (σ_L.symm i) j * x_A j)
    rw [hsum]
  · intro i
    unfold twoStepManifoldSum manifoldTangentCapture
    ring
  · unfold twoStepManifoldSum manifoldTangentCapture
    simp
    ring
  · intro heq
    have hdiff :
        twoStepManifoldSum α β (fun _ _ => 0) x_A x_B i₀ - twoStepManifoldSum α β (fun _ _ => 0) x_B x_A i₀ =
          -β * (x_A i₀ - x_B i₀) := by
      unfold twoStepManifoldSum manifoldTangentCapture
      simp
      ring
    rw [heq, sub_self] at hdiff
    have hne : -β * (x_A i₀ - x_B i₀) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hβ) (sub_ne_zero.mpr hAB)
    exact hne hdiff.symm

/-! ## 25. Arbitrary `$B_{\mathrm{eff}}$`-Effector Motor Fiber, Hollow Mean-Other Exchange & `1:1` Kinesthetic Proprioception (`S25`, Stage U4) -/

/-- Arbitrary `$E$`-effector hollow mean-other exchange
`(J_off @ Y)_{e,k} = (1 / max 1 (E - 1)) * ∑_{m ≠ e} Y_{m,k}` (`= 0` at `E = 1`, `= hollowExchange` at `E = 2`). -/
noncomputable def nEffectorHollowMeanExchange {E K : ℕ} (Y : Fin E → Fin K → ℝ) : Fin E → Fin K → ℝ :=
  fun e k =>
    ((1 : ℝ) / ((max 1 (E - 1) : ℕ) : ℝ)) *
      ∑ m : Fin E, (if e ≠ m then (1 : ℝ) else 0) * Y m k

/-- Arbitrary `$E$`-effector motor chord superposition `clipVal 0 1 (∑_{e : Fin E} Y_{e,k})`. -/
noncomputable def nEffectorChordCombine {E K : ℕ} (Y : Fin E → Fin K → ℝ) : Fin K → ℝ :=
  fun k => clipVal 0 1 (∑ e : Fin E, Y e k)

/-- Arbitrary `$E$`-effector mean-contracted spinal Hebbian/Oja outer sum
`(1 / max 1 E) * ∑_{e : Fin E} E_{e,k} * Act_{e,a}`. -/
noncomputable def nEffectorFiberOuterMean {E K A : ℕ}
    (Err : Fin E → Fin K → ℝ) (Act : Fin E → Fin A → ℝ) : Fin K → Fin A → ℝ :=
  fun k a => ((1 : ℝ) / ((max 1 E : ℕ) : ℝ)) * ∑ e : Fin E, Err e k * Act e a

/-- **Arbitrary `$S_E \times S_K$` Hollow Mean-Other Exchange, Chord Superposition, Zero-CrossTalk Spinal Oja & `E = 1, 2` Reduction (`D4`, `S25`, Stage U4):**
1. **Exact `$S_E \times S_K$` Equivariance (`D4` `eff_perm × motor_perm`):** `nEffectorHollowMeanExchange` commutes (`0` residual)
   with every effector permutation `σ_E ∈ S_E` and action/actuator permutation `σ_K ∈ S_K` for any `E : ℕ` (`1, 2, 3, 8+`);
2. **Unimanual `E = 1` Identity (`0` Self-Inhibition):** Vanishes identically (`= 0`) when `E = 1`;
3. **Bilateral `E = 2` Exact `0`-ULP Parity:** Reduces identically to §20's `hollowExchange` when `E = 2`;
4. **`$S_E$`-Invariant Chord Superposition & Effector-Contracted Spinal Oja:** `nEffectorChordCombine` lies in `[0, 1]^K`
   and is strictly invariant under `σ_E ∈ S_E` and equivariant under `σ_K ∈ S_K`, while `nEffectorFiberOuterMean` is
   strictly invariant under `σ_E ∈ S_E`. -/
theorem nEffectorHollowMeanExchange_equivariant_and_reduces_at_one_and_two
    {E K A : ℕ} (σ_E : Equiv.Perm (Fin E)) (σ_K : Equiv.Perm (Fin K))
    (Y : Fin E → Fin K → ℝ)
    (Err : Fin E → Fin K → ℝ) (Act : Fin E → Fin A → ℝ)
    (Y1 : Fin 1 → Fin K → ℝ)
    (Y2 : Fin 2 → Fin K → ℝ) :
    nEffectorHollowMeanExchange (permMat σ_E σ_K Y) =
        permMat σ_E σ_K (nEffectorHollowMeanExchange Y) ∧
      nEffectorHollowMeanExchange Y1 = (fun _ _ => 0) ∧
      nEffectorHollowMeanExchange Y2 = hollowExchange Y2 ∧
      (∀ k, 0 ≤ nEffectorChordCombine Y k ∧ nEffectorChordCombine Y k ≤ 1) ∧
      nEffectorChordCombine (permMat σ_E σ_K Y) = permVec σ_K (nEffectorChordCombine Y) ∧
      (∀ k a,
        nEffectorFiberOuterMean (fun e i => Err (σ_E e) i) (fun e j => Act (σ_E e) j) k a =
          nEffectorFiberOuterMean Err Act k a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext e k
    unfold nEffectorHollowMeanExchange permMat
    dsimp only
    have hcomp :=
      Equiv.sum_comp σ_E.symm
        (fun m' : Fin E => (if σ_E.symm e ≠ m' then (1 : ℝ) else 0) * Y m' (σ_K.symm k))
    rw [← hcomp]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro m _
    have hne : (σ_E.symm e ≠ σ_E.symm m) ↔ (e ≠ m) := not_congr σ_E.symm.injective.eq_iff
    simp only [hne]
  · funext e k
    unfold nEffectorHollowMeanExchange
    have hzero : ∀ m : Fin 1, (if e ≠ m then (1 : ℝ) else 0) * Y1 m k = 0 := by
      intro m
      have hem : e = m := Subsingleton.elim e m
      simp [hem]
    simp_rw [hzero]
    simp
  · funext e k
    unfold nEffectorHollowMeanExchange hollowExchange
    norm_num
  · intro k
    exact clipVal_mem_Icc 0 1 _ (by norm_num)
  · funext k
    unfold nEffectorChordCombine permMat permVec
    rw [Equiv.sum_comp σ_E.symm (fun e : Fin E => Y e (σ_K.symm k))]
  · intro k a
    unfold nEffectorFiberOuterMean
    congr 1
    exact Equiv.sum_comp σ_E (fun e : Fin E => Err e k * Act e a)

/-- `$S_E$`-invariant, `$S_A \times S_L$`-equivariant premotor kinesthetic efference prediction
`clipVal (-1) 1 ((1 / max 1 E) * ∑_{e : Fin E} ∑_{a : Fin A} W_kin_{i,a} * A_lat_{e,a})`. -/
noncomputable def kinestheticEfference {E A L : ℕ}
    (W_kin : Fin L → Fin A → ℝ) (A_lat : Fin E → Fin A → ℝ) : Fin L → ℝ :=
  fun i =>
    clipVal (-1) 1
      (((1 : ℝ) / ((max 1 E : ℕ) : ℝ)) *
        ∑ e : Fin E, ∑ a : Fin A, W_kin i a * A_lat e a)

/-- **`1:1` Kinesthetic Proprioception Distinguishes Overt Execution, Covert Hold & Physical Wall Stall (`D4`, `S25`, Stage U4):**
1. **Exact `$S_E$`-Invariance & `$S_A \times S_L$`-Equivariance:** `kinestheticEfference` is strictly invariant under
   effector permutation `σ_E ∈ S_E` and equivariant under action/latent permutations `(σ_A, σ_L)`;
2. **Overt Unimpeded Motion (`ext = u, int = u`, `0 < u ≤ 1`):** `0 < perceptExpected u u` (positive `Expected` coincidence
   confirming physical execution & causal agency);
3. **Covert Premotor Hold (`ext = 0, int = u`):** `perceptExpected 0 u = 0`, `perceptSurprise 0 u = 0`, and
   `perceptImagined 0 u = u` (`100%` vivid covert motor imagery with `0` world leak);
4. **Physical Wall Stall / External Resistance (`ext = -u, int = u`):** `perceptExpected (-u) u = 0`,
   `perceptSurprise (-u) u = -u`, and `perceptImagined (-u) u = u` (detects blocked physical motion purely from
   kinesthetic mismatch without any oracle `is_stalled` port). -/
theorem kinestheticProprioception_distinguishes_overt_covert_and_stall_and_equivariant
    {E A L : ℕ} (σ_E : Equiv.Perm (Fin E)) (σ_A : Equiv.Perm (Fin A)) (σ_L : Equiv.Perm (Fin L))
    (W_kin : Fin L → Fin A → ℝ) (A_lat : Fin E → Fin A → ℝ)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    kinestheticEfference (permMat σ_L σ_A W_kin) (permMat σ_E σ_A A_lat) =
        permVec σ_L (kinestheticEfference W_kin A_lat) ∧
      0 < perceptExpected u u ∧
      (perceptExpected 0 u = 0 ∧ perceptSurprise 0 u = 0 ∧ perceptImagined 0 u = u) ∧
      (perceptExpected (-u) u = 0 ∧ perceptSurprise (-u) u = -u ∧ perceptImagined (-u) u = u) := by
  have hclip_id : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → clipVal (-1) 1 z = z := by
    intro z hlo hhi
    unfold clipVal
    rw [max_eq_left hlo, min_eq_left hhi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    unfold kinestheticEfference permMat permVec
    have h1 :
        (∑ e : Fin E, ∑ a : Fin A, W_kin (σ_L.symm i) (σ_A.symm a) * A_lat (σ_E.symm e) (σ_A.symm a)) =
          ∑ e : Fin E, ∑ a : Fin A, W_kin (σ_L.symm i) a * A_lat (σ_E.symm e) a := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      exact Equiv.sum_comp σ_A.symm (fun a : Fin A => W_kin (σ_L.symm i) a * A_lat (σ_E.symm e) a)
    have h2 :
        (∑ e : Fin E, ∑ a : Fin A, W_kin (σ_L.symm i) a * A_lat (σ_E.symm e) a) =
          ∑ e : Fin E, ∑ a : Fin A, W_kin (σ_L.symm i) a * A_lat e a :=
      Equiv.sum_comp σ_E.symm (fun e : Fin E => ∑ a : Fin A, W_kin (σ_L.symm i) a * A_lat e a)
    rw [h1, h2]
  · unfold perceptExpected perceptCoincGate reluVal clipVal
    have hsq : 0 < u * u := mul_pos hu0 hu0
    have hmax1 : max (u * u) 0 = u * u := max_eq_left (le_of_lt hsq)
    rw [hmax1]
    have h4 : 0 < 4 * (u * u) := by linarith
    exact mul_pos (lt_min (lt_max_of_lt_left h4) (by norm_num)) hu0
  · have hexp0 : perceptExpected 0 u = 0 := by
      unfold perceptExpected
      ring
    have hsurp0 : perceptSurprise 0 u = 0 := by
      unfold perceptSurprise
      rw [hexp0, sub_zero]
      exact hclip_id 0 (by norm_num) (by norm_num)
    have himag0 : perceptImagined 0 u = u := by
      unfold perceptImagined
      rw [hexp0, sub_zero]
      exact hclip_id u (by linarith) hu1
    exact ⟨hexp0, hsurp0, himag0⟩
  · have hneg : -u * u ≤ 0 := by nlinarith
    have hgate_neg : perceptCoincGate (-u) u = 0 := by
      unfold perceptCoincGate reluVal clipVal
      rw [max_eq_right hneg]
      norm_num
    have hexp_neg : perceptExpected (-u) u = 0 := by
      unfold perceptExpected
      rw [hgate_neg, zero_mul]
    have hsurp_neg : perceptSurprise (-u) u = -u := by
      unfold perceptSurprise
      rw [hexp_neg, sub_zero]
      exact hclip_id (-u) (by linarith) (by linarith)
    have himag_neg : perceptImagined (-u) u = u := by
      unfold perceptImagined
      rw [hexp_neg, sub_zero]
      exact hclip_id u (by linarith) hu1
    exact ⟨hexp_neg, hsurp_neg, himag_neg⟩

/-! ## 26. Dual-Mode Internal Cognition: Mode 1 Covert Premotor Re-Uptake & Mode 2 Background Incubation Pop-Out (`S26`, Stage U5) -/

/-- Permute all three axes `(percept_perm × sensory_perm × motor_perm)` of rank-3 re-afference tensor
`W_reaff : Fin P → Fin L → Fin A → ℝ`. -/
def permRank3 {P L A : ℕ}
    (σ_P : Equiv.Perm (Fin P)) (σ_L : Equiv.Perm (Fin L)) (σ_A : Equiv.Perm (Fin A))
    (W : Fin P → Fin L → Fin A → ℝ) : Fin P → Fin L → Fin A → ℝ :=
  fun p l a => W (σ_P.symm p) (σ_L.symm l) (σ_A.symm a)

/-- Mode 1 covert premotor re-uptake (`g_exec = 0`, `0` world leak) projecting covert action proposal `act : Fin A → ℝ`
through overt-calibrated rank-3 `W_reaff : Fin P → Fin L → Fin A → ℝ` directly into `X_int : Fin P → Fin L → ℝ`
of `Stage U1`'s Coupled Perceptual Pool. -/
noncomputable def covertPremotorReuptake {P L A : ℕ}
    (g_cov : ℝ) (W : Fin P → Fin L → Fin A → ℝ) (act : Fin A → ℝ) : Fin P → Fin L → ℝ :=
  fun p l => clipVal (-1) 1 (g_cov * ∑ a : Fin A, W p l a * act a)

/-- Second-step premotor proposal driven by re-uptaken internal perceptual chart `X_int : Fin P → Fin L → ℝ`
(`Step 1 → Percept 1 → Step 2` Mind's Eye / Inner Speech chaining, retiring terminal 1-step `c_thought`). -/
noncomputable def covertSecondStepAction {P L A : ℕ}
    (K_pol : Fin A → Fin P → Fin L → ℝ) (X_int : Fin P → Fin L → ℝ) : Fin A → ℝ :=
  fun a => clipVal 0 1 (∑ p : Fin P, ∑ l : Fin L, K_pol a p l * X_int p l)

/-- **Mode 1 Covert Premotor Re-Uptake Chains Multi-Step Percepts, Obeys `P3` Mute Nursery & Extinguishes Within `8` Ticks (`D4`, `P3`, `S26`, Stage U5):**
1. **Exact `$S_P \times S_L \times S_A$` Equivariance & Box Invariance (`D4`):** `covertPremotorReuptake` lies in `[-1, 1]^{P × L}`
   and commutes (`0` residual) with every `(σ_P, σ_L, σ_A) ∈ S_P × S_L × S_A`;
2. **Pure `Imagined` Reality Monitoring (`ext = 0`, `0` World Leak):** When external receptors are silent (`ext = 0`),
   re-uptaken perception registers `Expected = 0`, `Surprise = 0`, and `100%` vivid `Imagined = covertPremotorReuptake`;
3. **`P3` Mute-Nursery Zero Re-Afference:** Any unpracticed/mute sensory chart (`∀ l a, W p_mute l a = 0`) receives
   identically `0` covert re-afference (`0` innate hallucinated inner speech before overt sensorimotor calibration);
4. **Multi-Step Mind's Eye Chaining (`Step 1 → Percept 1 → Step 2`):** Step-1 covert premotor emission `a1` evokes positive
   internal percept `Percept 1` (`0 < covertPremotorReuptake 1 W a1 p_vis l0`), which in turn drives positive Step-2 premotor
   proposal `a2` (`0 < covertSecondStepAction K_pol (covertPremotorReuptake 1 W a1) a2`);
5. **Un-Reinforced `<= 8`-Tick Extinction:** Without positive `Phi_val` progress (`3/4` geometric contraction per tick),
   any covert rehearsal amplitude `e0 ∈ [0, 1]` decays strictly below `1/8` within `8` ticks (`(3/4)^8 * e0 < 1/8`). -/
theorem covertPremotorReuptake_chains_multistep_percepts_muteNursery_zero_and_extinguishes
    {P L A : ℕ}
    (σ_P : Equiv.Perm (Fin P)) (σ_L : Equiv.Perm (Fin L)) (σ_A : Equiv.Perm (Fin A))
    (g_cov : ℝ)
    (W : Fin P → Fin L → Fin A → ℝ) (a1 : Fin A → ℝ)
    (K_pol : Fin A → Fin P → Fin L → ℝ)
    (p_mute p_vis : Fin P) (l0 : Fin L) (a2 : Fin A)
    (hmute : ∀ l a, W p_mute l a = 0)
    (hstep1 : 0 < ∑ a : Fin A, W p_vis l0 a * a1 a)
    (hchain : 0 < ∑ p : Fin P, ∑ l : Fin L, K_pol a2 p l * clipVal (-1) 1 (∑ a : Fin A, W p l a * a1 a))
    (e0 : ℝ) (_he0_pos : 0 ≤ e0) (he0_le : e0 ≤ 1) :
    covertPremotorReuptake g_cov (permRank3 σ_P σ_L σ_A W) (permVec σ_A a1) =
        permMat σ_P σ_L (covertPremotorReuptake g_cov W a1) ∧
      (∀ p l, -1 ≤ covertPremotorReuptake g_cov W a1 p l ∧ covertPremotorReuptake g_cov W a1 p l ≤ 1) ∧
      (∀ p l,
        perceptExpected 0 (covertPremotorReuptake g_cov W a1 p l) = 0 ∧
          perceptSurprise 0 (covertPremotorReuptake g_cov W a1 p l) = 0 ∧
          perceptImagined 0 (covertPremotorReuptake g_cov W a1 p l) = covertPremotorReuptake g_cov W a1 p l) ∧
      (∀ l : Fin L, covertPremotorReuptake g_cov W a1 p_mute l = 0) ∧
      (0 < covertPremotorReuptake 1 W a1 p_vis l0 ∧
        0 < covertSecondStepAction K_pol (covertPremotorReuptake 1 W a1) a2) ∧
      (3 / 4 : ℝ) ^ 8 * e0 < 1 / 8 := by
  have hclip_id : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → clipVal (-1) 1 z = z := by
    intro z hlo hhi
    unfold clipVal
    rw [max_eq_left hlo, min_eq_left hhi]
  have hclip_pos11 : ∀ z : ℝ, 0 < z → 0 < clipVal (-1) 1 z := by
    intro z hz
    unfold clipVal
    exact lt_min (lt_max_of_lt_left hz) (by norm_num)
  have hclip_pos01 : ∀ z : ℝ, 0 < z → 0 < clipVal 0 1 z := by
    intro z hz
    unfold clipVal
    exact lt_min (lt_max_of_lt_left hz) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext p l
    unfold covertPremotorReuptake permRank3 permVec permMat
    congr 1
    congr 1
    exact Equiv.sum_comp σ_A.symm (fun a : Fin A => W (σ_P.symm p) (σ_L.symm l) a * a1 a)
  · intro p l
    exact clipVal_mem_Icc (-1) 1 _ (by norm_num)
  · intro p l
    set u := covertPremotorReuptake g_cov W a1 p l
    have hu : -1 ≤ u ∧ u ≤ 1 := clipVal_mem_Icc (-1) 1 _ (by norm_num)
    have hexp0 : perceptExpected 0 u = 0 := by
      unfold perceptExpected
      ring
    have hsurp0 : perceptSurprise 0 u = 0 := by
      unfold perceptSurprise
      rw [hexp0, sub_zero]
      exact hclip_id 0 (by norm_num) (by norm_num)
    have himag0 : perceptImagined 0 u = u := by
      unfold perceptImagined
      rw [hexp0, sub_zero]
      exact hclip_id u hu.1 hu.2
    exact ⟨hexp0, hsurp0, himag0⟩
  · intro l
    unfold covertPremotorReuptake
    simp only [hmute, zero_mul, Finset.sum_const_zero, mul_zero]
    exact hclip_id 0 (by norm_num) (by norm_num)
  · constructor
    · unfold covertPremotorReuptake
      rw [one_mul]
      exact hclip_pos11 _ hstep1
    · have hre1 :
          covertPremotorReuptake 1 W a1 =
            fun p l => clipVal (-1) 1 (∑ a : Fin A, W p l a * a1 a) := by
        funext p l
        unfold covertPremotorReuptake
        rw [one_mul]
      rw [hre1]
      unfold covertSecondStepAction
      exact hclip_pos01 _ hchain
  · have hpow : (3 / 4 : ℝ) ^ 8 * e0 ≤ (3 / 4 : ℝ) ^ 8 * 1 :=
      mul_le_mul_of_nonneg_left he0_le (by norm_num)
    linarith

/-- Mode 2 sub-perceptual background incubation trajectory evolving across cortical manifold operator `W_bg : Fin L → Fin L → ℝ`
(`W_rel`, `K_ctx`, and `K_sat` associative flow) below foreground perceptual threshold. -/
noncomputable def backgroundIncubationStep {L : ℕ}
    (W_bg : Fin L → Fin L → ℝ) (s_bg : Fin L → ℝ) : Fin L → ℝ :=
  fun i => clipVal (-1) 1 ((3 / 4 : ℝ) * s_bg i + (1 / 4 : ℝ) * ∑ j : Fin L, W_bg i j * s_bg j)

/-- Mode 2 `"Aha!"` resonance pop-out gate `clipVal 0 1 (4 * reluVal (dphi - θ))` opened strictly when predicted
`Phi_val` gain `dphi` jumps above threshold `θ`. -/
noncomputable def backgroundPopOutGate (θ dphi : ℝ) : ℝ :=
  clipVal 0 1 (4 * reluVal (dphi - θ))

/-- **Mode 2 Sub-Perceptual Background Incubation Stays Silent Below Resonance & Pops Out on `Phi_val` Jump (`D4`, `S26`, Stage U5):**
1. **Exact `$S_L$` Equivariance, Box Bounds & Zero Rest Perturbation (`D4`):** `backgroundIncubationStep` lies in `[-1, 1]^L`,
   vanishes identically at rest (`s_bg = 0`), and commutes (`0` residual) with every `σ_L ∈ S_L`;
2. **Sub-Perceptual Silence During Routine Work (`dphi_low ≤ θ`):** `backgroundPopOutGate θ dphi_low = 0` (`0` foreground
   perceptual intrusion while background latent propagation searches);
3. **`"Aha!"` Foreground Pop-Out on `Phi_val` Resonance (`θ < dphi_high`):** `0 < backgroundPopOutGate θ dphi_high` and
   `backgroundPopOutGate θ dphi_high ≤ 1`, surfacing the incubated latent state into Mode 1 perception and working memory `M_wm`. -/
theorem backgroundIncubation_phiValResonance_triggers_popOut_and_equivariant
    {L : ℕ} (σ_L : Equiv.Perm (Fin L))
    (W_bg : Fin L → Fin L → ℝ) (s_bg : Fin L → ℝ)
    (θ dphi_low dphi_high : ℝ)
    (hlow : dphi_low ≤ θ) (hhigh : θ < dphi_high) :
    backgroundIncubationStep (permMat σ_L σ_L W_bg) (permVec σ_L s_bg) =
        permVec σ_L (backgroundIncubationStep W_bg s_bg) ∧
      ((∀ i, -1 ≤ backgroundIncubationStep W_bg s_bg i ∧ backgroundIncubationStep W_bg s_bg i ≤ 1) ∧
        backgroundIncubationStep W_bg (fun _ => 0) = (fun _ => 0)) ∧
      backgroundPopOutGate θ dphi_low = 0 ∧
      (0 < backgroundPopOutGate θ dphi_high ∧ backgroundPopOutGate θ dphi_high ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    unfold backgroundIncubationStep permMat permVec
    congr 1
    congr 1
    congr 1
    exact Equiv.sum_comp σ_L.symm (fun j : Fin L => W_bg (σ_L.symm i) j * s_bg j)
  · constructor
    · intro i
      exact clipVal_mem_Icc (-1) 1 _ (by norm_num)
    · funext i
      unfold backgroundIncubationStep
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      unfold clipVal
      norm_num
  · unfold backgroundPopOutGate reluVal clipVal
    have hle : dphi_low - θ ≤ 0 := by linarith
    rw [max_eq_right hle]
    norm_num
  · constructor
    · have hgt : 0 < dphi_high - θ := by linarith
      have hrel : reluVal (dphi_high - θ) = dphi_high - θ := max_eq_left (le_of_lt hgt)
      unfold backgroundPopOutGate
      rw [hrel]
      unfold clipVal
      exact lt_min (lt_max_of_lt_left (by linarith)) (by norm_num)
    · exact (clipVal_mem_Icc 0 1 _ (by norm_num)).2

/-! ## 27. Pure-Physics Somatic Body Firewall, Universal Single-Signature Nerves (`S_aff`), Blood-Covariance Visceral Docking & Continuous Basal-Ganglia/Spinal Force Plant (`S27`, Stage A1) -/

/-- Thalamocortical relay projecting universal single-signature afferent nerve bundle
`S_aff : Fin B → Fin N → ℝ` (`[B_aff, d_nerve]`) through per-tract thalamic relay nuclei
`W_thal : Fin B → Fin C → Fin N → ℝ` (`[B_aff, d_col, d_nerve]`) into cortical columns `[-1, 1]^{B × C}`. -/
noncomputable def thalamocorticalRelay {B C N : ℕ}
    (W_thal : Fin B → Fin C → Fin N → ℝ) (S_aff : Fin B → Fin N → ℝ) : Fin B → Fin C → ℝ :=
  fun p c => clipVal (-1) 1 (∑ n : Fin N, W_thal p c n * S_aff p n)

/-- Insular blood-covariance docking step (`0` `"Pay"`/`"Loss"` nerve port tags): correlates unlabeled afferent
nerve volleys `S_aff : Fin B → Fin N → ℝ` against phasic bloodstream shift `d_blood : ℝ`. -/
noncomputable def bloodCovarianceDockStep {B N : ℕ}
    (dt lam : ℝ) (W_ins S_aff : Fin B → Fin N → ℝ) (d_blood : ℝ) : Fin B → Fin N → ℝ :=
  fun p n => (1 - dt * lam) * W_ins p n + dt * (d_blood * S_aff p n)

/-- Insular visceral feeling readout `clipVal (-1) 1 (∑_{p,n} W_ins_{p,n} * S_aff_{p,n})`. -/
noncomputable def insularVisceralReadout {B N : ℕ}
    (W_ins S_aff : Fin B → Fin N → ℝ) : ℝ :=
  clipVal (-1) 1 (∑ p : Fin B, ∑ n : Fin N, W_ins p n * S_aff p n)

/-- **Universal Single-Signature Afferent Nerve Relay & Tag-Free Blood-Covariance Visceral Docking (`D4`, `D6`, `S27`, Stage A1):**
1. **Exact `$S_B \times S_C \times S_N$` Thalamocortical Equivariance, Box Bounds & Zero Rest Perturbation (`D4`):**
   `thalamocorticalRelay` lies in `[-1, 1]^{B × C}`, vanishes identically at rest (`S_aff = 0`), and commutes
   (`0` residual) with every `(σ_B, σ_C, σ_N) ∈ S_B × S_C × S_N`;
2. **Exact `$S_B \times S_N$` Insular Blood-Covariance Equivariance & Invariance (`0` `"Pay"`/`"Loss"` Nerve Tags):**
   `bloodCovarianceDockStep` commutes with `(σ_B, σ_N)` and `insularVisceralReadout` is strictly invariant under `(σ_B, σ_N)`;
3. **Positive Nutrient vs. Negative Stress Visceral Docking From Unlabeled Nerves:** Starting from blank birth weights
   (`W_ins = 0`, `0 < dt`), any active nerve volley (`0 < ∑_{p,n} (S_aff p n)^2`) paired with rising blood fuel (`0 < d_pos`)
   docks strictly positive appetitive valence (`0 < insularVisceralReadout ...`), whereas pairing with negative blood viability
   shift (`d_neg < 0`) docks strictly negative aversive valence (`insularVisceralReadout ... < 0`). -/
theorem universalAfferentNerve_thalamocorticalRelay_and_bloodCovarianceVisceralDocking_equivariant
    {B C N : ℕ}
    (σ_B : Equiv.Perm (Fin B)) (σ_C : Equiv.Perm (Fin C)) (σ_N : Equiv.Perm (Fin N))
    (W_thal : Fin B → Fin C → Fin N → ℝ)
    (W_ins S_aff : Fin B → Fin N → ℝ)
    (dt lam d_pos d_neg : ℝ)
    (hdt : 0 < dt) (hdpos : 0 < d_pos) (hdneg : d_neg < 0)
    (hsq : 0 < ∑ p : Fin B, ∑ n : Fin N, (S_aff p n) ^ 2) :
    thalamocorticalRelay (permRank3 σ_B σ_C σ_N W_thal) (permMat σ_B σ_N S_aff) =
        permMat σ_B σ_C (thalamocorticalRelay W_thal S_aff) ∧
      ((∀ p c, -1 ≤ thalamocorticalRelay W_thal S_aff p c ∧ thalamocorticalRelay W_thal S_aff p c ≤ 1) ∧
        thalamocorticalRelay W_thal (fun _ _ => 0) = (fun _ _ => 0)) ∧
      bloodCovarianceDockStep dt lam (permMat σ_B σ_N W_ins) (permMat σ_B σ_N S_aff) d_pos =
        permMat σ_B σ_N (bloodCovarianceDockStep dt lam W_ins S_aff d_pos) ∧
      insularVisceralReadout (permMat σ_B σ_N W_ins) (permMat σ_B σ_N S_aff) =
        insularVisceralReadout W_ins S_aff ∧
      0 < insularVisceralReadout (bloodCovarianceDockStep dt lam (fun _ _ => 0) S_aff d_pos) S_aff ∧
      insularVisceralReadout (bloodCovarianceDockStep dt lam (fun _ _ => 0) S_aff d_neg) S_aff < 0 := by
  have hsum_dock : ∀ db : ℝ,
      (∑ p : Fin B, ∑ n : Fin N, bloodCovarianceDockStep dt lam (fun _ _ => 0) S_aff db p n * S_aff p n) =
        (dt * db) * (∑ p : Fin B, ∑ n : Fin N, (S_aff p n) ^ 2) := by
    intro db
    unfold bloodCovarianceDockStep
    simp only [mul_zero, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext p c
    unfold thalamocorticalRelay permRank3 permMat
    congr 1
    exact Equiv.sum_comp σ_N.symm (fun n : Fin N => W_thal (σ_B.symm p) (σ_C.symm c) n * S_aff (σ_B.symm p) n)
  · constructor
    · intro p c
      exact clipVal_mem_Icc (-1) 1 _ (by norm_num)
    · funext p c
      unfold thalamocorticalRelay
      simp only [mul_zero, Finset.sum_const_zero]
      unfold clipVal
      norm_num
  · funext p n
    unfold bloodCovarianceDockStep permMat
    rfl
  · unfold insularVisceralReadout permMat
    congr 1
    have houter :
        (∑ p : Fin B, ∑ n : Fin N, W_ins (σ_B.symm p) (σ_N.symm n) * S_aff (σ_B.symm p) (σ_N.symm n)) =
          ∑ p : Fin B, ∑ n : Fin N, W_ins (σ_B.symm p) n * S_aff (σ_B.symm p) n := by
      refine Finset.sum_congr rfl ?_
      intro p _
      exact Equiv.sum_comp σ_N.symm (fun n : Fin N => W_ins (σ_B.symm p) n * S_aff (σ_B.symm p) n)
    rw [houter]
    exact Equiv.sum_comp σ_B.symm (fun p : Fin B => ∑ n : Fin N, W_ins p n * S_aff p n)
  · unfold insularVisceralReadout
    rw [hsum_dock d_pos]
    have hpos : 0 < (dt * d_pos) * (∑ p : Fin B, ∑ n : Fin N, (S_aff p n) ^ 2) :=
      mul_pos (mul_pos hdt hdpos) hsq
    unfold clipVal
    exact lt_min (lt_max_of_lt_left hpos) (by norm_num)
  · unfold insularVisceralReadout
    rw [hsum_dock d_neg]
    have hneg : (dt * d_neg) * (∑ p : Fin B, ∑ n : Fin N, (S_aff p n) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdt hdneg) hsq
    unfold clipVal
    exact min_lt_of_left_lt (max_lt hneg (by norm_num))

/-- Smooth rational Basal-Ganglia `D1` Go vs. `STN/D2` NoGo disinhibitory execution gate
`clipVal 0 1 (reluVal (go - nogo) / (ε + reluVal go + reluVal nogo))` (`0` `select`, `0` `integrate_and_fire`). -/
noncomputable def bgDisinhibitionGate {E : ℕ}
    (ε : ℝ) (d1_go stn_nogo : Fin E → ℝ) : Fin E → ℝ :=
  fun e =>
    clipVal 0 1
      (reluVal (d1_go e - stn_nogo e) / (ε + reluVal (d1_go e) + reluVal (stn_nogo e)))

/-- Continuous Renshaw-inhibited spinal force plant (`0` `select`, `0` `amax`, `0` `kernel_draw`)
superposing `E` smooth effector contractions into `[0, 1]^K` physical muscle forces. -/
noncomputable def continuousRenshawSpinalForce {E A K : ℕ}
    (g_exec : Fin E → ℝ) (W_sp : Fin K → Fin A → ℝ)
    (A_eff : Fin E → Fin A → ℝ) (Y_prev : Fin E → Fin K → ℝ) (γ_ren : ℝ) : Fin K → ℝ :=
  nEffectorChordCombine (fun e k =>
    g_exec e *
      clipVal 0 1
        ((∑ a : Fin A, W_sp k a * A_eff e a) - γ_ren * nEffectorHollowMeanExchange Y_prev e k))

/-- **Continuous Basal-Ganglia Disinhibition & Renshaw Spinal Force Plant (`0` `select`/`amax`, `D1`, `D4`, `S27`, Stage A1):**
1. **Smooth `[0, 1]` Basal-Ganglia Disinhibition & `$S_E$` Equivariance (`D1`, `D4`):** For `ε > 0`, `bgDisinhibitionGate`
   lies in `[0, 1]^E`, commutes (`0` residual) with `σ_E ∈ S_E`, holds `0` identically under covert `STN` pause or rest
   (`d1_go e ≤ stn_nogo e → bgDisinhibitionGate = 0`), and opens strictly (`0 < bgDisinhibitionGate`) when `stn_nogo < d1_go`
   and `0 < d1_go`;
2. **Continuous Spinal Force Bounds, Covert Zero-Leak & `$S_E \times S_A \times S_K$` Equivariance:** `continuousRenshawSpinalForce`
   lies in `[0, 1]^K`, emits identically `0` peripheral muscle force during covert hold (`g_exec = 0`, `0` world leak!),
   and commutes (`0` residual) with every `(σ_E, σ_A, σ_K) ∈ S_E × S_A × S_K`. -/
theorem continuousBasalGangliaDisinhibition_and_renshawSpinalForce_smooth_bounded_and_equivariant
    {E A K : ℕ}
    (σ_E : Equiv.Perm (Fin E)) (σ_A : Equiv.Perm (Fin A)) (σ_K : Equiv.Perm (Fin K))
    (ε γ_ren : ℝ) (hε : 0 < ε)
    (d1_go stn_nogo : Fin E → ℝ)
    (W_sp : Fin K → Fin A → ℝ) (A_eff : Fin E → Fin A → ℝ) (Y_prev : Fin E → Fin K → ℝ)
    (e_hold e_go : Fin E)
    (hhold : d1_go e_hold ≤ stn_nogo e_hold)
    (hgo_gt : stn_nogo e_go < d1_go e_go) (_hgo_pos : 0 < d1_go e_go) :
    bgDisinhibitionGate ε (permVec σ_E d1_go) (permVec σ_E stn_nogo) =
        permVec σ_E (bgDisinhibitionGate ε d1_go stn_nogo) ∧
      (∀ e, 0 ≤ bgDisinhibitionGate ε d1_go stn_nogo e ∧ bgDisinhibitionGate ε d1_go stn_nogo e ≤ 1) ∧
      bgDisinhibitionGate ε d1_go stn_nogo e_hold = 0 ∧
      0 < bgDisinhibitionGate ε d1_go stn_nogo e_go ∧
      (∀ k,
        0 ≤ continuousRenshawSpinalForce (bgDisinhibitionGate ε d1_go stn_nogo) W_sp A_eff Y_prev γ_ren k ∧
          continuousRenshawSpinalForce (bgDisinhibitionGate ε d1_go stn_nogo) W_sp A_eff Y_prev γ_ren k ≤ 1) ∧
      continuousRenshawSpinalForce (fun _ => 0) W_sp A_eff Y_prev γ_ren = (fun _ => 0) ∧
      continuousRenshawSpinalForce
          (permVec σ_E (bgDisinhibitionGate ε d1_go stn_nogo))
          (permMat σ_K σ_A W_sp) (permMat σ_E σ_A A_eff) (permMat σ_E σ_K Y_prev) γ_ren =
        permVec σ_K (continuousRenshawSpinalForce (bgDisinhibitionGate ε d1_go stn_nogo) W_sp A_eff Y_prev γ_ren) := by
  have hrel_nonneg : ∀ x : ℝ, 0 ≤ reluVal x := fun x => le_max_right x 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext e
    unfold bgDisinhibitionGate permVec
    rfl
  · intro e
    exact clipVal_mem_Icc 0 1 _ (by norm_num)
  · unfold bgDisinhibitionGate
    have hle0 : d1_go e_hold - stn_nogo e_hold ≤ 0 := by linarith
    have hr0 : reluVal (d1_go e_hold - stn_nogo e_hold) = 0 := max_eq_right hle0
    rw [hr0, zero_div]
    unfold clipVal
    norm_num
  · unfold bgDisinhibitionGate
    have hdiff_pos : 0 < d1_go e_go - stn_nogo e_go := by linarith
    have hr_pos : 0 < reluVal (d1_go e_go - stn_nogo e_go) := lt_max_of_lt_left hdiff_pos
    have hden_pos : 0 < ε + reluVal (d1_go e_go) + reluVal (stn_nogo e_go) := by
      have h1 := hrel_nonneg (d1_go e_go)
      have h2 := hrel_nonneg (stn_nogo e_go)
      linarith
    have hq_pos :
        0 < reluVal (d1_go e_go - stn_nogo e_go) / (ε + reluVal (d1_go e_go) + reluVal (stn_nogo e_go)) :=
      div_pos hr_pos hden_pos
    unfold clipVal
    exact lt_min (lt_max_of_lt_left hq_pos) (by norm_num)
  · intro k
    unfold continuousRenshawSpinalForce nEffectorChordCombine
    exact clipVal_mem_Icc 0 1 _ (by norm_num)
  · funext k
    unfold continuousRenshawSpinalForce nEffectorChordCombine
    simp only [zero_mul, Finset.sum_const_zero]
    unfold clipVal
    norm_num
  · have hhol :=
      (nEffectorHollowMeanExchange_equivariant_and_reduces_at_one_and_two
        σ_E σ_K Y_prev (fun _ _ => 0) A_eff (fun _ _ => 0) (fun _ _ => 0)).1
    unfold continuousRenshawSpinalForce
    rw [hhol]
    have hmat :
        (fun e k =>
          permVec σ_E (bgDisinhibitionGate ε d1_go stn_nogo) e *
            clipVal 0 1
              ((∑ a : Fin A, permMat σ_K σ_A W_sp k a * permMat σ_E σ_A A_eff e a) -
                γ_ren * permMat σ_E σ_K (nEffectorHollowMeanExchange Y_prev) e k)) =
        permMat σ_E σ_K (fun e k =>
          bgDisinhibitionGate ε d1_go stn_nogo e *
            clipVal 0 1
              ((∑ a : Fin A, W_sp k a * A_eff e a) -
                γ_ren * nEffectorHollowMeanExchange Y_prev e k)) := by
      funext e k
      unfold permVec permMat
      congr 1
      congr 1
      congr 1
      exact Equiv.sum_comp σ_A.symm (fun a : Fin A => W_sp (σ_K.symm k) a * A_eff (σ_E.symm e) a)
    rw [hmat]
    exact
      (nEffectorHollowMeanExchange_equivariant_and_reduces_at_one_and_two
        σ_E σ_K
        (fun e k =>
          bgDisinhibitionGate ε d1_go stn_nogo e *
            clipVal 0 1
              ((∑ a : Fin A, W_sp k a * A_eff e a) -
                γ_ren * nEffectorHollowMeanExchange Y_prev e k))
        (fun _ _ => 0) A_eff (fun _ _ => 0) (fun _ _ => 0)).2.2.2.2.1

/-! ## §28. Uniform Sparse Cortical Column Sheet: Rational `k`-WTA & Action-Conditioned Operator Charts (Stage A2)

Mechanizes the clean-sheet Stage A2 cortical column sheet (`B_chart` unlabeled columns of width `d_col`,
zero `PoolUnit` discrete growth families, zero dictionaries, zero `0.99`-blur `x_lat` smoothie):
1. `corticalRationalKWTA` & `sparseCorticalSheet_rationalKWTA_suppresses_crossRoomBlur_and_equivariant`:
   subtracts the sheet mean and lateral-inhibition threshold `θ` before quadratic positive-floor normalization,
   cancelling `100%` of uniform common-mode room glare (`u + c_amb`), driving sub-threshold losing columns to
   exact `0` (yielding exact `0` overlap across disjoint column supports), and commuting (`0` residual) with
   every `(σ_B, σ_C) ∈ S_B × S_C`;
2. `factoredOperatorChartDelta` & `actionConditionedOperatorChart_predicts_stateTransformation_and_reversal_equivariant`:
   factored `[B_chart, d_act]` × `[B_chart, d_col]` action-conditioned transformation operator predicting
   `Δc_col` with exact `0` rest output, odd reversal flip (`-a_act ↦ -Δc_col`), and `$S_B \times S_C \times S_A$`
   permutation equivariance. -/

/-- Smooth rational sub-threshold `k`-WTA cortical column competition (`0` `select`, `0` `amax`, Stage A2 §28). -/
noncomputable def corticalRationalKWTA {B : ℕ}
    (ε θ : ℝ) (v : Fin B → ℝ) : Fin B → ℝ :=
  fun b =>
    (reluVal (v b - (∑ b' : Fin B, v b') / (B : ℝ) - θ)) ^ 2 /
      (ε + ∑ b' : Fin B, (reluVal (v b' - (∑ b'' : Fin B, v b'') / (B : ℝ) - θ)) ^ 2)

/-- **Uniform Sparse Cortical Column Sheet & Smooth Rational `k`-WTA (`D1`, `D4`, `S28`, Stage A2):**
1. **Common-Mode Room-Glare Cancellation:** Adding any uniform ambient offset `c_amb` across columns leaves
   `corticalRationalKWTA` strictly invariant (`kwta (u + c_amb) = kwta u`);
2. **`[0, 1]` Bounds, Sub-Threshold Loser Suppression & Disjoint-Support Zero Blur:** Every column weight lies
   in `[0, 1]`, any sub-threshold column (`u b_lose - mean(u) ≤ θ`) evaluates to exact `0`, and any two stimuli
   whose super-threshold columns are disjoint have exact `0` inner-product blur across the sheet;
3. **`$S_B \times S_C$` Cortical Sheet Equivariance (`D4`):** Both the `1D` column competition `corticalRationalKWTA`
   and the `2D` `[B_chart, d_col]` sparse cortical sheet commute (`0` residual) with `(σ_B, σ_C) ∈ S_B × S_C`. -/
theorem sparseCorticalSheet_rationalKWTA_suppresses_crossRoomBlur_and_equivariant
    {B C : ℕ}
    (hB : 0 < B)
    (σ_B : Equiv.Perm (Fin B)) (σ_C : Equiv.Perm (Fin C))
    (ε θ : ℝ) (hε : 0 < ε)
    (K_sheet : Fin B → Fin C → ℝ) (u : Fin B → ℝ) (c_in : Fin C → ℝ) (c_amb : ℝ) :
    (∀ b : Fin B, corticalRationalKWTA ε θ (fun b' => u b' + c_amb) b = corticalRationalKWTA ε θ u b) ∧
      (∀ b : Fin B, 0 ≤ corticalRationalKWTA ε θ u b ∧ corticalRationalKWTA ε θ u b ≤ 1) ∧
      (∀ b_lose : Fin B, u b_lose - (∑ b' : Fin B, u b') / (B : ℝ) ≤ θ → corticalRationalKWTA ε θ u b_lose = 0) ∧
      (∀ v1 v2 : Fin B → ℝ,
        (∀ b : Fin B,
          v1 b - (∑ b' : Fin B, v1 b') / (B : ℝ) ≤ θ ∨
            v2 b - (∑ b' : Fin B, v2 b') / (B : ℝ) ≤ θ) →
        ∑ b : Fin B, corticalRationalKWTA ε θ v1 b * corticalRationalKWTA ε θ v2 b = 0) ∧
      corticalRationalKWTA ε θ (permVec σ_B u) = permVec σ_B (corticalRationalKWTA ε θ u) ∧
      (fun b i =>
        corticalRationalKWTA ε θ (fun b' => ∑ j : Fin C, permMat σ_B σ_C K_sheet b' j * permVec σ_C c_in j) b *
          permVec σ_C c_in i) =
        permMat σ_B σ_C (fun b i =>
          corticalRationalKWTA ε θ (fun b' => ∑ j : Fin C, K_sheet b' j * c_in j) b * c_in i) := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hB)
  have hshift : ∀ b : Fin B,
      (u b + c_amb) - (∑ b' : Fin B, (u b' + c_amb)) / (B : ℝ) =
        u b - (∑ b' : Fin B, u b') / (B : ℝ) := by
    intro b
    have hsum_add : (∑ b' : Fin B, (u b' + c_amb)) = (∑ b' : Fin B, u b') + (B : ℝ) * c_amb := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_add]
    field_simp [hB_ne]
    ring
  have hden_pos : ∀ v : Fin B → ℝ,
      0 < ε + ∑ b' : Fin B, (reluVal (v b' - (∑ b'' : Fin B, v b'') / (B : ℝ) - θ)) ^ 2 := by
    intro v
    have hsum_nn : 0 ≤ ∑ b' : Fin B, (reluVal (v b' - (∑ b'' : Fin B, v b'') / (B : ℝ) - θ)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hkwta_zero : ∀ (v : Fin B → ℝ) (b : Fin B),
      v b - (∑ b' : Fin B, v b') / (B : ℝ) ≤ θ → corticalRationalKWTA ε θ v b = 0 := by
    intro v b hle
    unfold corticalRationalKWTA
    have hsub : v b - (∑ b' : Fin B, v b') / (B : ℝ) - θ ≤ 0 := by linarith
    have hr0 : reluVal (v b - (∑ b' : Fin B, v b') / (B : ℝ) - θ) = 0 := max_eq_right hsub
    rw [hr0]
    norm_num
  have hkwta_perm : ∀ v : Fin B → ℝ,
      corticalRationalKWTA ε θ (permVec σ_B v) = permVec σ_B (corticalRationalKWTA ε θ v) := by
    intro v
    have hsum_p : (∑ b' : Fin B, v (σ_B.symm b')) = ∑ b' : Fin B, v b' :=
      Equiv.sum_comp σ_B.symm v
    funext b
    unfold corticalRationalKWTA permVec
    simp only [hsum_p]
    congr 2
    exact Equiv.sum_comp σ_B.symm (fun b' : Fin B =>
      (reluVal (v b' - (∑ b'' : Fin B, v b'') / (B : ℝ) - θ)) ^ 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    unfold corticalRationalKWTA
    simp only [hshift]
  · intro b
    constructor
    · unfold corticalRationalKWTA
      exact div_nonneg (sq_nonneg _) (le_of_lt (hden_pos u))
    · unfold corticalRationalKWTA
      rw [div_le_one (hden_pos u)]
      let f_sq : Fin B → ℝ := fun b' => (reluVal (u b' - (∑ b'' : Fin B, u b'') / (B : ℝ) - θ)) ^ 2
      have hle_sum : f_sq b ≤ ∑ b' : Fin B, f_sq b' :=
        Finset.single_le_sum (f := f_sq) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      dsimp only [f_sq] at hle_sum
      linarith
  · intro b_lose hle
    exact hkwta_zero u b_lose hle
  · intro v1 v2 hdisj
    refine Finset.sum_eq_zero ?_
    intro b _
    rcases hdisj b with h1 | h2
    · rw [hkwta_zero v1 b h1, zero_mul]
    · rw [hkwta_zero v2 b h2, mul_zero]
  · exact hkwta_perm u
  · have hproj :
        (fun b' : Fin B => ∑ j : Fin C, permMat σ_B σ_C K_sheet b' j * permVec σ_C c_in j) =
          permVec σ_B (fun b' : Fin B => ∑ j : Fin C, K_sheet b' j * c_in j) := by
      funext b'
      unfold permMat permVec
      exact Equiv.sum_comp σ_C.symm (fun j : Fin C => K_sheet (σ_B.symm b') j * c_in j)
    funext b i
    rw [hproj, hkwta_perm]
    rfl

/-- Factored action-conditioned cortical transformation/operator chart readout (`0` rank-3 matrix bloat, Stage A2 §28). -/
noncomputable def factoredOperatorChartDelta {B C A : ℕ}
    (w_chart : Fin B → ℝ) (C_op_act : Fin B → Fin A → ℝ)
    (C_op_delta : Fin B → Fin C → ℝ) (a_act : Fin A → ℝ) : Fin C → ℝ :=
  fun i =>
    ∑ b : Fin B, (w_chart b * (∑ a : Fin A, C_op_act b a * a_act a)) * C_op_delta b i

/-- **Action-Conditioned Transformation/Operator Charts & Reversal Equivariance (`D1`, `D4`, `S28`, Stage A2):**
1. **Motor-Rest Stationarity:** At zero motor efference (`a_act = 0`), `factoredOperatorChartDelta` predicts
   identically `0` state transformation;
2. **Antipodal Reversal Odd Symmetry:** Reversing the motor command (`a_act ↦ -a_act`) flips the predicted
   transformation vector antipodally (`Δc ↦ -Δc`);
3. **`$S_B \times S_C \times S_A$` Permutation Equivariance (`D4`):** `factoredOperatorChartDelta` commutes
   (`0` residual) with every `(σ_B, σ_C, σ_A) ∈ S_B × S_C × S_A`. -/
theorem actionConditionedOperatorChart_predicts_stateTransformation_and_reversal_equivariant
    {B C A : ℕ}
    (σ_B : Equiv.Perm (Fin B)) (σ_C : Equiv.Perm (Fin C)) (σ_A : Equiv.Perm (Fin A))
    (w_chart : Fin B → ℝ) (C_op_act : Fin B → Fin A → ℝ)
    (C_op_delta : Fin B → Fin C → ℝ) (a_act : Fin A → ℝ) :
    factoredOperatorChartDelta w_chart C_op_act C_op_delta (fun _ => 0) = (fun _ => 0) ∧
      factoredOperatorChartDelta w_chart C_op_act C_op_delta (fun a => -a_act a) =
        (fun i => -factoredOperatorChartDelta w_chart C_op_act C_op_delta a_act i) ∧
      factoredOperatorChartDelta
          (permVec σ_B w_chart) (permMat σ_B σ_A C_op_act)
          (permMat σ_B σ_C C_op_delta) (permVec σ_A a_act) =
        permVec σ_C (factoredOperatorChartDelta w_chart C_op_act C_op_delta a_act) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    unfold factoredOperatorChartDelta
    simp
  · funext i
    unfold factoredOperatorChartDelta
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  · funext i
    unfold factoredOperatorChartDelta permVec permMat
    have hinner : ∀ b : Fin B,
        (∑ a : Fin A, C_op_act (σ_B.symm b) (σ_A.symm a) * a_act (σ_A.symm a)) =
          ∑ a : Fin A, C_op_act (σ_B.symm b) a * a_act a := by
      intro b
      exact Equiv.sum_comp σ_A.symm (fun a : Fin A => C_op_act (σ_B.symm b) a * a_act a)
    simp only [hinner]
    exact Equiv.sum_comp σ_B.symm (fun b : Fin B =>
      (w_chart b * ∑ a : Fin A, C_op_act b a * a_act a) * C_op_delta b (σ_C.symm i))

/-!
## §29. Stage A3: Prefrontal Working-Memory Pointers (`M_wm`), Egocentric Self-Motion & External Offloading
-/

/-- Unlabeled `[B_wm, d_col]` prefrontal working-memory pointer step with salience capture and
factored action-conditioned egocentric self-motion bearing rotation (`0` enumerated slots, Stage A3 §29). -/
noncomputable def prefrontalPointerStep {W C A : ℕ}
    (M_wm : Fin W → Fin C → ℝ) (g_cap : Fin W → ℝ) (c_target : Fin C → ℝ)
    (W_rot_a : Fin A → ℝ) (W_rot_c : Fin C → Fin C → ℝ) (a_act : Fin A → ℝ) :
    Fin W → Fin C → ℝ :=
  fun k i =>
    (1 - g_cap k) * M_wm k i + g_cap k * c_target i +
      (∑ a : Fin A, W_rot_a a * a_act a) * (∑ j : Fin C, W_rot_c i j * M_wm k j)

/-- **Prefrontal Pointer Capture, Continuous Egocentric Rotation & `$S_W \times S_C \times S_A$` Equivariance (`D1`, `D4`, `S29`, Stage A3):**
1. **Occluded Stationary Persistence:** At zero capture (`g_cap = 0`) and zero self-motion (`a_act = 0`),
   every prefrontal pointer holds its cortical target vector without drift (`prefrontalPointerStep = M_wm`);
2. **Full Salience Capture:** At unit capture (`g_cap = 1`) and zero self-motion (`a_act = 0`), pointers
   latch onto `c_target` smoothly without digital `select` switches;
3. **Antipodal Egocentric Self-Motion Bearing Rotation:** Reversing self-motion (`a_act ↦ -a_act`) flips the
   egocentric pointer bearing increment antipodally (`ΔM_wm ↦ -ΔM_wm`);
4. **`$S_W \times S_C \times S_A$` Permutation Equivariance (`D4`):** `prefrontalPointerStep` commutes (`0` residual)
   with every `(σ_W, σ_C, σ_A) ∈ S_W × S_C × S_A` (`0` `wm_reg_0..2` slot bias). -/
theorem prefrontalPointerCapture_egocentricRotation_and_biasedCompetitionFocus_equivariant
    {W C A : ℕ}
    (σ_W : Equiv.Perm (Fin W)) (σ_C : Equiv.Perm (Fin C)) (σ_A : Equiv.Perm (Fin A))
    (M_wm : Fin W → Fin C → ℝ) (g_cap : Fin W → ℝ) (c_target : Fin C → ℝ)
    (W_rot_a : Fin A → ℝ) (W_rot_c : Fin C → Fin C → ℝ) (a_act : Fin A → ℝ) :
    prefrontalPointerStep M_wm (fun _ => 0) c_target W_rot_a W_rot_c (fun _ => 0) = M_wm ∧
      prefrontalPointerStep M_wm (fun _ => 1) c_target W_rot_a W_rot_c (fun _ => 0) = (fun _ i => c_target i) ∧
      (∀ k i,
        prefrontalPointerStep M_wm (fun _ => 0) c_target W_rot_a W_rot_c (fun a => -a_act a) k i - M_wm k i =
          -(prefrontalPointerStep M_wm (fun _ => 0) c_target W_rot_a W_rot_c a_act k i - M_wm k i)) ∧
      prefrontalPointerStep
          (permMat σ_W σ_C M_wm) (permVec σ_W g_cap) (permVec σ_C c_target)
          (permVec σ_A W_rot_a) (permMat σ_C σ_C W_rot_c) (permVec σ_A a_act) =
        permMat σ_W σ_C (prefrontalPointerStep M_wm g_cap c_target W_rot_a W_rot_c a_act) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k i
    unfold prefrontalPointerStep
    simp
  · funext k i
    unfold prefrontalPointerStep
    simp
  · intro k i
    unfold prefrontalPointerStep
    simp only [sub_zero, one_mul, zero_mul, add_zero, mul_neg, Finset.sum_neg_distrib]
    ring
  · funext k i
    unfold prefrontalPointerStep permMat permVec
    have ha :
        (∑ a : Fin A, W_rot_a (σ_A.symm a) * a_act (σ_A.symm a)) =
          ∑ a : Fin A, W_rot_a a * a_act a :=
      Equiv.sum_comp σ_A.symm (fun a : Fin A => W_rot_a a * a_act a)
    have hc :
        (∑ j : Fin C, W_rot_c (σ_C.symm i) (σ_C.symm j) * M_wm (σ_W.symm k) (σ_C.symm j)) =
          ∑ j : Fin C, W_rot_c (σ_C.symm i) j * M_wm (σ_W.symm k) j :=
      Equiv.sum_comp σ_C.symm (fun j : Fin C => W_rot_c (σ_C.symm i) j * M_wm (σ_W.symm k) j)
    rw [ha, hc]

/-- Mean L1 occupancy load across the unlabeled `[B_wm, d_col]` prefrontal pointer pool (Stage A3 §29). -/
noncomputable def wmCrowdingLoad {W C : ℕ} (M_wm : Fin W → Fin C → ℝ) : ℝ :=
  (∑ k : Fin W, ∑ i : Fin C, |M_wm k i|) / ((W : ℝ) * (C : ℝ))

/-- Feeling Dimension 5 (`v_aff_4`): cognitive clarity + visible-mark offloading relief minus crowding strain. -/
noncomputable def wmDimension5Clarity {W C : ℕ}
    (c_clarity g_offload g_crowd θ_crowd : ℝ) (M_wm : Fin W → Fin C → ℝ) (e_mark : ℝ) : ℝ :=
  c_clarity + g_offload * e_mark - g_crowd * reluVal (wmCrowdingLoad M_wm - θ_crowd)

/-- **Working-Memory Crowding Strain vs. Visible-Mark Offloading Relief (`D1`, `D4`, `S29`, Stage A3):**
1. **Nonnegativity & Crowding Strain Drop:** `wmCrowdingLoad` is always nonnegative, and whenever internal
   pointer load exceeds `θ_crowd` without an externalized mark (`e_mark = 0`), Dimension-5 clarity drops
   strictly below baseline `c_clarity`;
2. **External Offloading Relief:** Offloading state onto a visible external mark (`0 < e_mark`) while
   releasing crowded internal pointers (`wmCrowdingLoad M_relieved ≤ θ_crowd`) strictly raises Dimension-5
   clarity above both `c_clarity` and the crowded un-offloaded state;
3. **`$S_W \times S_C$` Invariance (`D4`):** Both `wmCrowdingLoad` and `wmDimension5Clarity` are strictly
   invariant (`0` residual) under `(σ_W, σ_C) ∈ S_W × S_C`. -/
theorem workingMemoryCrowdingStrain_relieved_by_visibleMarkOffloading_and_equivariant
    {W C : ℕ} (hW : 0 < W) (hC : 0 < C)
    (σ_W : Equiv.Perm (Fin W)) (σ_C : Equiv.Perm (Fin C))
    (M_crowded M_relieved : Fin W → Fin C → ℝ)
    (c_clarity g_offload g_crowd θ_crowd e_mark : ℝ)
    (hg_off : 0 < g_offload) (hg_cr : 0 < g_crowd) (he_mk : 0 < e_mark) :
    0 ≤ wmCrowdingLoad M_crowded ∧
      (θ_crowd < wmCrowdingLoad M_crowded →
        wmCrowdingLoad M_relieved ≤ θ_crowd →
        wmDimension5Clarity c_clarity g_offload g_crowd θ_crowd M_crowded 0 < c_clarity ∧
          c_clarity < wmDimension5Clarity c_clarity g_offload g_crowd θ_crowd M_relieved e_mark ∧
          wmDimension5Clarity c_clarity g_offload g_crowd θ_crowd M_crowded 0 <
            wmDimension5Clarity c_clarity g_offload g_crowd θ_crowd M_relieved e_mark) ∧
      wmDimension5Clarity c_clarity g_offload g_crowd θ_crowd (permMat σ_W σ_C M_crowded) e_mark =
        wmDimension5Clarity c_clarity g_offload g_crowd θ_crowd M_crowded e_mark := by
  have hWC_pos : 0 < (W : ℝ) * (C : ℝ) := mul_pos (Nat.cast_pos.mpr hW) (Nat.cast_pos.mpr hC)
  have hload_perm : wmCrowdingLoad (permMat σ_W σ_C M_crowded) = wmCrowdingLoad M_crowded := by
    unfold wmCrowdingLoad permMat
    congr 1
    calc
      (∑ k : Fin W, ∑ i : Fin C, |M_crowded (σ_W.symm k) (σ_C.symm i)|)
        = ∑ k : Fin W, ∑ i : Fin C, |M_crowded (σ_W.symm k) i| := by
            refine Finset.sum_congr rfl ?_
            intro k _
            exact Equiv.sum_comp σ_C.symm (fun i : Fin C => |M_crowded (σ_W.symm k) i|)
      _ = ∑ k : Fin W, ∑ i : Fin C, |M_crowded k i| :=
            Equiv.sum_comp σ_W.symm (fun k : Fin W => ∑ i : Fin C, |M_crowded k i|)
  refine ⟨?_, ?_, ?_⟩
  · unfold wmCrowdingLoad
    exact div_nonneg
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      (le_of_lt hWC_pos)
  · intro hcr hrel
    unfold wmDimension5Clarity
    have hr_cr : reluVal (wmCrowdingLoad M_crowded - θ_crowd) = wmCrowdingLoad M_crowded - θ_crowd :=
      max_eq_left (by linarith)
    have hr_rel : reluVal (wmCrowdingLoad M_relieved - θ_crowd) = 0 :=
      max_eq_right (by linarith)
    rw [hr_cr, hr_rel]
    have hpen_pos : 0 < g_crowd * (wmCrowdingLoad M_crowded - θ_crowd) :=
      mul_pos hg_cr (by linarith)
    have hoff_pos : 0 < g_offload * e_mark := mul_pos hg_off he_mk
    refine ⟨by linarith, by linarith, by linarith⟩
  · unfold wmDimension5Clarity
    rw [hload_perm]

/-!
## §30. Stage A4: Unified Cerebellar-Thalamic Predictive Operator (`F_cereb`) & Dual-Mode Internal Cognition
-/

/-- `D1`-polynomial Hermite cubic bleed purifier `P_2(x) = 3x^2 - 2x^3` (`0` `select`, quadratic covert extinction, Stage A4 §30). -/
def hermiteBleedPurifier (x : ℝ) : ℝ :=
  3 * x ^ 2 - 2 * x ^ 3

/-- Factored cerebellar-thalamic predictive operator mapping `(w_chart, a_act)` to `[B_aff, d_col]` thalamic expectation (Stage A4 §30). -/
noncomputable def cerebellarThalamicPred {P B C A : ℕ}
    (w_chart : Fin B → ℝ) (W_cb_c : Fin B → Fin C → ℝ)
    (W_cb_a : Fin B → Fin A → ℝ) (W_cb_p : Fin P → Fin B → ℝ)
    (a_act : Fin A → ℝ) : Fin P → Fin C → ℝ :=
  fun p i =>
    ∑ b : Fin B, W_cb_p p b * (w_chart b * (∑ a : Fin A, W_cb_a b a * a_act a)) * W_cb_c b i

/-- **Unified Cerebellar-Thalamic Operator, Hermite Covert Extinction & `$S_P \times S_B \times S_C \times S_A$` Equivariance (`D1`, `D4`, `P3`, `S30`, Stage A4):**
1. **Hermite Bleed Purification:** `hermiteBleedPurifier` maps `0 ↦ 0` and `1 ↦ 1`, preserves `[0, 1]`, and
   quadratically suppresses sub-unit bleed (`P_2(g) ≤ 3g^2` for `0 ≤ g`) for rapid `<= 8`-tick covert extinction;
2. **`P3` Mute-Nursery Zero & Motor-Rest Stationarity:** Any unpracticed/mute sensory tract (`W_cb_p p_mute = 0`)
   receives identically `0` covert or overt prediction, and zero motor drive (`a_act = 0`) yields `0` prediction;
3. **Antipodal Action Odd Symmetry:** Reversing premotor command (`a_act ↦ -a_act`) flips predicted thalamic
   change antipodally (`ΔX ↦ -ΔX`);
4. **`$S_P \times S_B \times S_C \times S_A$` Permutation Equivariance (`D4`):** `cerebellarThalamicPred` commutes
   (`0` residual) with every `(σ_P, σ_B, σ_C, σ_A) ∈ S_P × S_B × S_C × S_A`. -/
theorem cerebellarThalamicOperator_unifies_overtReafference_and_multistepCovertChaining_equivariant
    {P B C A : ℕ}
    (σ_P : Equiv.Perm (Fin P)) (σ_B : Equiv.Perm (Fin B))
    (σ_C : Equiv.Perm (Fin C)) (σ_A : Equiv.Perm (Fin A))
    (w_chart : Fin B → ℝ) (W_cb_c : Fin B → Fin C → ℝ)
    (W_cb_a : Fin B → Fin A → ℝ) (W_cb_p : Fin P → Fin B → ℝ)
    (a_act : Fin A → ℝ) (g_cov : ℝ) :
    hermiteBleedPurifier 0 = 0 ∧
      hermiteBleedPurifier 1 = 1 ∧
      (0 ≤ g_cov → g_cov ≤ 1 →
        0 ≤ hermiteBleedPurifier g_cov ∧
          hermiteBleedPurifier g_cov ≤ 1 ∧
          hermiteBleedPurifier g_cov ≤ 3 * g_cov ^ 2) ∧
      (∀ p_mute : Fin P, (∀ b : Fin B, W_cb_p p_mute b = 0) →
        ∀ i : Fin C, cerebellarThalamicPred w_chart W_cb_c W_cb_a W_cb_p a_act p_mute i = 0) ∧
      cerebellarThalamicPred w_chart W_cb_c W_cb_a W_cb_p (fun _ => 0) = (fun _ _ => 0) ∧
      cerebellarThalamicPred w_chart W_cb_c W_cb_a W_cb_p (fun a => -a_act a) =
        (fun p i => -cerebellarThalamicPred w_chart W_cb_c W_cb_a W_cb_p a_act p i) ∧
      cerebellarThalamicPred
          (permVec σ_B w_chart) (permMat σ_B σ_C W_cb_c)
          (permMat σ_B σ_A W_cb_a) (permMat σ_P σ_B W_cb_p) (permVec σ_A a_act) =
        permMat σ_P σ_C (cerebellarThalamicPred w_chart W_cb_c W_cb_a W_cb_p a_act) := by
  refine ⟨by unfold hermiteBleedPurifier; norm_num, by unfold hermiteBleedPurifier; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro hg0 hg1
    unfold hermiteBleedPurifier
    have hlow : 0 ≤ g_cov ^ 2 * (3 - 2 * g_cov) :=
      mul_nonneg (sq_nonneg g_cov) (by linarith)
    have hhigh : 0 ≤ (1 - g_cov) ^ 2 * (1 + 2 * g_cov) :=
      mul_nonneg (sq_nonneg (1 - g_cov)) (by linarith)
    have hcube : 0 ≤ 2 * g_cov ^ 3 := by
      have h2 : 0 ≤ g_cov ^ 2 := sq_nonneg g_cov
      have h3 : 0 ≤ g_cov ^ 2 * g_cov := mul_nonneg h2 hg0
      linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro p_mute hmute i
    unfold cerebellarThalamicPred
    simp [hmute]
  · funext p i
    unfold cerebellarThalamicPred
    simp
  · funext p i
    unfold cerebellarThalamicPred
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  · funext p i
    unfold cerebellarThalamicPred permVec permMat
    have ha : ∀ b : Fin B,
        (∑ a : Fin A, W_cb_a (σ_B.symm b) (σ_A.symm a) * a_act (σ_A.symm a)) =
          ∑ a : Fin A, W_cb_a (σ_B.symm b) a * a_act a := by
      intro b
      exact Equiv.sum_comp σ_A.symm (fun a : Fin A => W_cb_a (σ_B.symm b) a * a_act a)
    simp only [ha]
    exact Equiv.sum_comp σ_B.symm (fun b : Fin B =>
      W_cb_p (σ_P.symm p) b * (w_chart b * ∑ a : Fin A, W_cb_a b a * a_act a) * W_cb_c b (σ_C.symm i))

/-- Active multi-chart prediction variance across the `[B_chart, d_col]` cortical sheet (Stage A4 §30). -/
noncomputable def crossChartDisagreement {B C : ℕ}
    (w_chart : Fin B → ℝ) (C_pred : Fin B → Fin C → ℝ) (c_mean : Fin C → ℝ) : ℝ :=
  (∑ b : Fin B, w_chart b * ∑ i : Fin C, (C_pred b i - c_mean i) ^ 2) / (B : ℝ)

/-- Calm-pause Mode 2 background operator resonance pop-out gate (`0` during acute shocks or below `θ_pop`, Stage A4 §30). -/
noncomputable def mode2OperatorResonanceGate {B : ℕ}
    (g_quiet θ_pop : ℝ) (v_op : Fin B → ℝ) : ℝ :=
  g_quiet * ∑ b : Fin B, reluVal (v_op b - θ_pop)

/-- **Cross-Chart Disagreement & Mode 2 Background Operator Resonance (`D1`, `D4`, `S30`, Stage A4):**
1. **Nonnegativity & Consensus Zero:** For nonnegative chart weights `w_chart ≥ 0`, `crossChartDisagreement ≥ 0`,
   vanishing whenever active charts agree on `c_mean`;
2. **Acute-Shock & Sub-Threshold Mode 2 Silence:** `mode2OperatorResonanceGate` vanishes identically during acute
   external shock/execution (`g_quiet = 0`) and whenever background resonance remains sub-threshold (`v_op ≤ θ_pop`);
3. **`$S_B \times S_C$` Invariance (`D4`):** Both `crossChartDisagreement` and `mode2OperatorResonanceGate` are
   strictly invariant (`0` residual) under `(σ_B, σ_C) ∈ S_B × S_C`. -/
theorem crossChartDisagreement_and_mode2OperatorResonance_drive_activeHypothesisTesting_equivariant
    {B C : ℕ} (hB : 0 < B)
    (σ_B : Equiv.Perm (Fin B)) (σ_C : Equiv.Perm (Fin C))
    (w_chart : Fin B → ℝ) (C_pred : Fin B → Fin C → ℝ) (c_mean : Fin C → ℝ)
    (v_op : Fin B → ℝ) (θ_pop g_quiet : ℝ) :
    ((∀ b : Fin B, 0 ≤ w_chart b) → 0 ≤ crossChartDisagreement w_chart C_pred c_mean) ∧
      ((∀ b : Fin B, ∀ i : Fin C, C_pred b i = c_mean i) →
        crossChartDisagreement w_chart C_pred c_mean = 0) ∧
      mode2OperatorResonanceGate 0 θ_pop v_op = 0 ∧
      ((∀ b : Fin B, v_op b ≤ θ_pop) → mode2OperatorResonanceGate g_quiet θ_pop v_op = 0) ∧
      crossChartDisagreement (permVec σ_B w_chart) (permMat σ_B σ_C C_pred) (permVec σ_C c_mean) =
        crossChartDisagreement w_chart C_pred c_mean ∧
      mode2OperatorResonanceGate g_quiet θ_pop (permVec σ_B v_op) =
        mode2OperatorResonanceGate g_quiet θ_pop v_op := by
  have hB_pos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hw
    unfold crossChartDisagreement
    exact div_nonneg
      (Finset.sum_nonneg (fun b _ =>
        mul_nonneg (hw b) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
      (le_of_lt hB_pos)
  · intro hcons
    unfold crossChartDisagreement
    simp [hcons]
  · unfold mode2OperatorResonanceGate
    simp
  · intro hsub
    unfold mode2OperatorResonanceGate
    have hzero : ∑ b : Fin B, reluVal (v_op b - θ_pop) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro b _
      exact max_eq_right (by linarith [hsub b])
    rw [hzero, mul_zero]
  · unfold crossChartDisagreement permVec permMat
    congr 1
    have hinner : ∀ b : Fin B,
        (∑ i : Fin C, (C_pred (σ_B.symm b) (σ_C.symm i) - c_mean (σ_C.symm i)) ^ 2) =
          ∑ i : Fin C, (C_pred (σ_B.symm b) i - c_mean i) ^ 2 := by
      intro b
      exact Equiv.sum_comp σ_C.symm (fun i : Fin C => (C_pred (σ_B.symm b) i - c_mean i) ^ 2)
    simp only [hinner]
    exact Equiv.sum_comp σ_B.symm (fun b : Fin B =>
      w_chart b * ∑ i : Fin C, (C_pred b i - c_mean i) ^ 2)
  · unfold mode2OperatorResonanceGate permVec
    congr 1
    exact Equiv.sum_comp σ_B.symm (fun b : Fin B => reluVal (v_op b - θ_pop))

/-! ## §31. Clean-Sheet Pure-Anatomy Stage A5 — Unified Cortical-to-Insular Feeling Predictor, Zero-Food Sensorimotor Compression Curiosity & Wake-Tagged Generative NREM Sleep Replay -/

/-- Unified cortical-to-insular `6D` feeling shift evaluation (`Δv_aff → ΔPhi_val`):
    contracts local feeling-manifold gradient `grad_phi : Fin D → ℝ` against predicted feeling
    shift `W_aff @ c_col`. -/
def insularFeelingDeltaPred {D C : ℕ}
    (grad_phi : Fin D → ℝ) (W_aff : Fin D → Fin C → ℝ) (c_col : Fin C → ℝ) : ℝ :=
  ∑ d : Fin D, grad_phi d * ∑ i : Fin C, W_aff d i * c_col i

/-- Rational redescending zero-food sensorimotor compression curiosity:
    `relu(act_e) * relu(err_learn) / (1 + relu(β_n) * bar_noise ^ 2)`.
    Vanishes at motor rest (`act_e = 0`) and on static inert rocks (`err_learn = 0`), fires
    strictly positive on learnable zero-food causal mechanisms, and suppresses chronic
    uncompressible white noise (`bar_noise ^ 2 >> 0`). -/
noncomputable def sensorimotorCompressionCuriosity
    (act_e err_learn bar_noise β_n : ℝ) : ℝ :=
  (reluVal act_e * reluVal err_learn) / (1 + reluVal β_n * bar_noise ^ 2)

/-- **Stage A5 Theorem 1 (`unifiedInsularFeelingPredictor_zeroFoodCuriosity_and_comfortWindow_equivariant`):**
    1. **Comfort-window / zero-gradient neutrality:** `grad_phi = 0 → insularFeelingDeltaPred = 0`.
    2. **Zero-column neutrality:** `c_col = 0 → insularFeelingDeltaPred = 0`.
    3. **Comfort-window sign flip:** Negating `grad_phi` (hungry uphill vs. gorged downhill) negates
       `insularFeelingDeltaPred`.
    4. **Zero-food curiosity nonnegativity, static-block zero & learnable positivity:**
       `0 ≤ sensorimotorCompressionCuriosity`, `err_learn = 0 → 0`, `act_e = 0 → 0`, and when
       `0 < act_e` and `0 < err_learn`, `0 < sensorimotorCompressionCuriosity`.
    5. **`S_C` (`col_perm`) invariance:** Permuting cortical columns identically in `W_aff` and
       `c_col` leaves `insularFeelingDeltaPred` invariant. -/
theorem unifiedInsularFeelingPredictor_zeroFoodCuriosity_and_comfortWindow_equivariant
    {D C : ℕ} (σ_C : Equiv.Perm (Fin C))
    (grad_phi : Fin D → ℝ) (W_aff : Fin D → Fin C → ℝ) (c_col : Fin C → ℝ)
    (act_e err_learn bar_noise β_n : ℝ) :
    insularFeelingDeltaPred (fun _ => 0) W_aff c_col = 0 ∧
      insularFeelingDeltaPred grad_phi W_aff (fun _ => 0) = 0 ∧
      insularFeelingDeltaPred (fun d => -grad_phi d) W_aff c_col =
        -insularFeelingDeltaPred grad_phi W_aff c_col ∧
      0 ≤ sensorimotorCompressionCuriosity act_e err_learn bar_noise β_n ∧
      sensorimotorCompressionCuriosity act_e 0 bar_noise β_n = 0 ∧
      sensorimotorCompressionCuriosity 0 err_learn bar_noise β_n = 0 ∧
      (0 < act_e → 0 < err_learn →
        0 < sensorimotorCompressionCuriosity act_e err_learn bar_noise β_n) ∧
      insularFeelingDeltaPred grad_phi (fun d i => W_aff d (σ_C.symm i)) (permVec σ_C c_col) =
        insularFeelingDeltaPred grad_phi W_aff c_col := by
  have hden_pos : 0 < 1 + reluVal β_n * bar_noise ^ 2 := by
    have h1 : 0 ≤ reluVal β_n := le_max_right _ _
    have h2 : 0 ≤ bar_noise ^ 2 := sq_nonneg bar_noise
    linarith [mul_nonneg h1 h2]
  have hrelu_zero : reluVal 0 = 0 := max_self 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold insularFeelingDeltaPred
    simp
  · unfold insularFeelingDeltaPred
    simp
  · unfold insularFeelingDeltaPred
    simp [neg_mul, Finset.sum_neg_distrib]
  · unfold sensorimotorCompressionCuriosity
    exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (le_of_lt hden_pos)
  · unfold sensorimotorCompressionCuriosity
    simp [hrelu_zero]
  · unfold sensorimotorCompressionCuriosity
    simp [hrelu_zero]
  · intro ha he
    unfold sensorimotorCompressionCuriosity
    have ha' : 0 < reluVal act_e := lt_of_lt_of_le ha (le_max_left _ _)
    have he' : 0 < reluVal err_learn := lt_of_lt_of_le he (le_max_left _ _)
    exact div_pos (mul_pos ha' he') hden_pos
  · unfold insularFeelingDeltaPred permVec
    refine Finset.sum_congr rfl ?_
    intro d _
    congr 1
    exact Equiv.sum_comp σ_C.symm (fun i : Fin C => W_aff d i * c_col i)

/-- Wake-tagged generative NREM sleep trajectory replay update:
    `(1 - dt * lam * (s_gate * tag_w b)) * W_slow b i + dt * lam * (s_gate * tag_w b) * ((1/2) * W_fast b i + (1/2) * R_gen b i)`,
    blending wake fast weights `W_fast` with cerebellar/sequence NREM replay target `R_gen` strictly
    on wake-tagged charts during sleep (`s_gate > 0`). -/
noncomputable def generativeSleepReplayStep {B C : ℕ}
    (dt lam s_gate : ℝ) (tag_w : Fin B → ℝ)
    (W_slow W_fast R_gen : Fin B → Fin C → ℝ) (b : Fin B) (i : Fin C) : ℝ :=
  (1 - dt * lam * (s_gate * tag_w b)) * W_slow b i +
    dt * lam * (s_gate * tag_w b) * ((1 / 2 : ℝ) * W_fast b i + (1 / 2 : ℝ) * R_gen b i)

/-- **Stage A5 Theorem 2 (`generativeSleepTrajectoryReplay_distills_operatorCharts_and_holds_drought_zero`):**
    1. **Awake drought lock:** `s_gate = 0 → generativeSleepReplayStep = W_slow` (`0.0` awake drift!).
    2. **Untagged chart protection:** `tag_w b = 0 → generativeSleepReplayStep b = W_slow b`
       (unanchored charts never drift during NREM replay!).
    3. **Inductive `[-B_box, B_box]` closure:** When `0 ≤ dt * lam * (s_gate * tag_w b) ≤ 1` and
       `|W_slow|, |W_fast|, |R_gen| ≤ B_box`, `|generativeSleepReplayStep| ≤ B_box`.
    4. **`S_B × S_C` (`chart_perm × col_perm`) equivariance:** Commutes identically with `permMat`. -/
theorem generativeSleepTrajectoryReplay_distills_operatorCharts_and_holds_drought_zero
    {B C : ℕ} (σ_B : Equiv.Perm (Fin B)) (σ_C : Equiv.Perm (Fin C))
    (dt lam s_gate B_box : ℝ) (tag_w : Fin B → ℝ)
    (W_slow W_fast R_gen : Fin B → Fin C → ℝ) :
    generativeSleepReplayStep dt lam 0 tag_w W_slow W_fast R_gen = W_slow ∧
      (∀ b : Fin B, tag_w b = 0 → ∀ i : Fin C,
        generativeSleepReplayStep dt lam s_gate tag_w W_slow W_fast R_gen b i = W_slow b i) ∧
      (0 ≤ B_box →
        (∀ b : Fin B, 0 ≤ dt * lam * (s_gate * tag_w b) ∧ dt * lam * (s_gate * tag_w b) ≤ 1) →
        (∀ b : Fin B, ∀ i : Fin C, |W_slow b i| ≤ B_box) →
        (∀ b : Fin B, ∀ i : Fin C, |W_fast b i| ≤ B_box) →
        (∀ b : Fin B, ∀ i : Fin C, |R_gen b i| ≤ B_box) →
        ∀ b : Fin B, ∀ i : Fin C,
          |generativeSleepReplayStep dt lam s_gate tag_w W_slow W_fast R_gen b i| ≤ B_box) ∧
      generativeSleepReplayStep dt lam s_gate (permVec σ_B tag_w)
        (permMat σ_B σ_C W_slow) (permMat σ_B σ_C W_fast) (permMat σ_B σ_C R_gen) =
        permMat σ_B σ_C (generativeSleepReplayStep dt lam s_gate tag_w W_slow W_fast R_gen) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext b i
    unfold generativeSleepReplayStep
    ring
  · intro b htag i
    unfold generativeSleepReplayStep
    rw [htag]
    ring
  · intro _hB hrate hWs hWf hRg b i
    unfold generativeSleepReplayStep
    have ⟨hα_lo, hα_hi⟩ := hrate b
    have ⟨hWs_lo, hWs_hi⟩ := abs_le.mp (hWs b i)
    have ⟨hWf_lo, hWf_hi⟩ := abs_le.mp (hWf b i)
    have ⟨hRg_lo, hRg_hi⟩ := abs_le.mp (hRg b i)
    have h1m : 0 ≤ 1 - dt * lam * (s_gate * tag_w b) := by linarith
    have hm_lo : -B_box ≤ (1 / 2 : ℝ) * W_fast b i + (1 / 2 : ℝ) * R_gen b i := by linarith
    have hm_hi : (1 / 2 : ℝ) * W_fast b i + (1 / 2 : ℝ) * R_gen b i ≤ B_box := by linarith
    rw [abs_le]
    constructor
    · have hp1 : 0 ≤ (1 - dt * lam * (s_gate * tag_w b)) * (W_slow b i + B_box) :=
        mul_nonneg h1m (by linarith)
      have hp2 : 0 ≤ (dt * lam * (s_gate * tag_w b)) *
          (((1 / 2 : ℝ) * W_fast b i + (1 / 2 : ℝ) * R_gen b i) + B_box) :=
        mul_nonneg hα_lo (by linarith)
      linarith
    · have hq1 : 0 ≤ (1 - dt * lam * (s_gate * tag_w b)) * (B_box - W_slow b i) :=
        mul_nonneg h1m (by linarith)
      have hq2 : 0 ≤ (dt * lam * (s_gate * tag_w b)) *
          (B_box - ((1 / 2 : ℝ) * W_fast b i + (1 / 2 : ℝ) * R_gen b i)) :=
        mul_nonneg hα_lo (by linarith)
      linarith
  · ext b i
    unfold generativeSleepReplayStep permVec permMat
    rfl

end Physis.Developmental
