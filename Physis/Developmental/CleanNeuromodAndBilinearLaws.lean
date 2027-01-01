import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ReasoningParity
import Physis.Developmental.SocialCommonsLaws
import Physis.Developmental.EmbodiedChartLaws

/-!
# Clean Generic Neuromodulation, Alliesthesia, Signed RPE, Symmetric 2nd-Order Reward & Fast Bilinear Context Laws

Formalizes the generic physiological & neuromodulatory laws of the canonical embodied mind (`D1–D6`, `P1–P7`),
with zero social-named states, zero hardcoded wire indices, and zero moral scripting (`P4` clean):
1. `alliesthesiaPay_bounds_and_suppression` — homeostatic satiety suppresses full-stomach caloric salience while preserving positive maintenance floor `(1 - g_sat) * pay > 0`.
2. `signedRPE_registers_unmet_expectation` — unclipped signed Weber RPE `pay - bar_rew ∈ [-1, 1]` registers negative prediction error on unmet expectation (`pay < bar_rew`).
3. `secondOrderRewardStep_mem_Icc`, `secondOrderRewardStep_standing_no_runaway`, `secondOrderRewardStep_transfers_on_zero_somatic_pay` — symmetric `P4` dual of `secondOrderPainStep` chaining secondary reward onset `nm_rew` without standing daydream wireheading.
4. `restraintDecRate_pos_floor_and_monotone` — serotonergic conflict brake (`nm_5ht`) slows decision-oscillator rate to extend rollout deliberation while preserving strict positive floor `r_base - g_5ht > 0` (`D2`).
5. `arousalLrGate_bounds_and_monotone` & `adaptDampedGuess_zero_at_timeout` — arousal-gated associative plasticity floor and boredom/adaptation timeout (*David on the ladder*) on unconfirmed standing valence guesses.
-/

open scoped BigOperators

namespace Physis.Developmental
noncomputable section

/-! ## 1. Homeostatic Alliesthesia (`alliesthesiaPay`) -/

/-- Satiety-modulated effective caloric reward `pay * (1 - g_sat * sat)`. -/
def alliesthesiaPay (pay g_sat sat : ℝ) : ℝ :=
  pay * (1 - g_sat * sat)

/-- **Alliesthesia Bounds & Full-Stomach Suppression:** For `0 ≤ pay ≤ 1`, `0 < g_sat < 1`,
and `sat ∈ [0, 1]`, `alliesthesiaPay` stays strictly non-negative in `[0, pay]`, equals `pay`
when hungry (`sat = 0`), and strictly drops to `(1 - g_sat) * pay < pay` when full (`sat = 1`). -/
theorem alliesthesiaPay_bounds_and_suppression
    (pay g_sat sat : ℝ)
    (hpay0 : 0 ≤ pay) (_hpay1 : pay ≤ 1)
    (hg0 : 0 < g_sat) (hg1 : g_sat < 1)
    (hs0 : 0 ≤ sat) (hs1 : sat ≤ 1) :
    0 ≤ alliesthesiaPay pay g_sat sat ∧
      alliesthesiaPay pay g_sat sat ≤ pay ∧
      alliesthesiaPay pay g_sat 0 = pay ∧
      (0 < pay → alliesthesiaPay pay g_sat 1 < alliesthesiaPay pay g_sat 0) := by
  unfold alliesthesiaPay
  have hfac0 : 0 ≤ 1 - g_sat * sat := by nlinarith
  have hfac1 : 1 - g_sat * sat ≤ 1 := by nlinarith
  refine ⟨mul_nonneg hpay0 hfac0, ?_, by ring, ?_⟩
  · nlinarith
  · intro hpos
    nlinarith

/-! ## 2. Signed Reward Prediction Error (`signedRPE`) -/

/-- **Signed RPE Registers Unmet Expectation:** Unlike `relu(pay - bar_rew)` which vanishes when
`pay = 0 < bar_rew`, signed `pay - bar_rew` is strictly negative on unmet expectation while remaining
bounded in `[-1, 1]` for `pay, bar_rew ∈ [0, 1]`. -/
theorem signedRPE_registers_unmet_expectation
    (pay bar_rew : ℝ)
    (hp0 : 0 ≤ pay) (hp1 : pay ≤ 1) (hb0 : 0 ≤ bar_rew) (hb1 : bar_rew ≤ 1) :
    (-1 ≤ pay - bar_rew ∧ pay - bar_rew ≤ 1) ∧
      (pay < bar_rew → pay - bar_rew < 0 ∧ reluVal (pay - bar_rew) = 0) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro hlt
  refine ⟨by linarith, ?_⟩
  unfold reluVal
  exact max_eq_right (by linarith)

/-! ## 3. Symmetric Second-Order Reward Conditioning (`secondOrderRewardStep`) -/

/-- Clipped second-order reward prediction error `clipVal (-1) 1 (pay + alpha_obs * nm_rew - pred)`. -/
def secondOrderRewardErr (pay alpha_obs nm_rew pred : ℝ) : ℝ :=
  clipVal (-1) 1 (pay + alpha_obs * nm_rew - pred)

/-- Single-synapse leaky second-order reward predictor step (symmetric `P4` dual of `secondOrderPainStep`). -/
def secondOrderRewardStep (dt lam w gamma pay alpha_obs nm_rew pred x : ℝ) : ℝ :=
  (1 - dt * lam) * w + dt * (gamma * secondOrderRewardErr pay alpha_obs nm_rew pred * x)

/-- **`D2` Box Closure for `secondOrderRewardStep`.** -/
theorem secondOrderRewardStep_mem_Icc
    (dt lam w gamma pay alpha_obs nm_rew pred x B : ℝ)
    (hdt : 0 ≤ dt) (hlam0 : 0 ≤ dt * lam) (hlam1 : dt * lam ≤ 1)
    (hgam : 0 ≤ gamma) (hB : 0 ≤ B) (hcap : gamma ≤ lam * B)
    (hw : -B ≤ w ∧ w ≤ B) (hx : -1 ≤ x ∧ x ≤ 1) :
    -B ≤ secondOrderRewardStep dt lam w gamma pay alpha_obs nm_rew pred x ∧
      secondOrderRewardStep dt lam w gamma pay alpha_obs nm_rew pred x ≤ B :=
  secondOrderPainStep_mem_Icc dt lam w gamma pay alpha_obs nm_rew pred x B
    hdt hlam0 hlam1 hgam hB hcap hw hx

/-- **Zero Standing-Thought Reward Runaway:** On any constant cue (`v_now = v_prev`),
`onsetSecondaryTD v v = 0`, preventing standing daydream reward wireheading. -/
theorem secondOrderRewardStep_standing_no_runaway
    (dt lam w gamma alpha_obs v pred x : ℝ) :
    secondOrderRewardStep dt lam w gamma 0 alpha_obs (onsetSecondaryTD v v) pred x =
      secondOrderRewardStep dt lam w gamma 0 0 0 pred x :=
  secondOrderPainStep_standing_no_runaway dt lam w gamma alpha_obs v pred x

/-- **Observational Positive Consequence Transfer (`P2` Zero-Somatic Pay):** When `pay = 0` yet
grounded secondary onset `nm_rew > 0` fires on `x > 0`, `W_rew_pred` strictly increases. -/
theorem secondOrderRewardStep_transfers_on_zero_somatic_pay
    (dt lam gamma alpha_obs nm_rew x : ℝ)
    (hdt : 0 < dt) (hgam : 0 < gamma) (halp : 0 < alpha_obs)
    (hnm : 0 < nm_rew) (hle1 : alpha_obs * nm_rew ≤ 1) (hx : 0 < x) :
    0 < secondOrderRewardStep dt lam 0 gamma 0 alpha_obs nm_rew 0 x :=
  secondOrderPainStep_transfers_on_zero_somatic_loss dt lam gamma alpha_obs nm_rew x
    hdt hgam halp hnm hle1 hx

/-! ## 4. Serotonergic Deliberative Restraint (`restraintDecRate`) -/

/-- Conflict-braked decision oscillator rate preserving strict positive floor `r_base - g_5ht > 0`. -/
def restraintDecRate (r_base g_5ht nm_5ht extra : ℝ) : ℝ :=
  (r_base - g_5ht * nm_5ht) + extra

/-- **Positive Floor & Deliberation Extension Law:** Whenever `0 ≤ g_5ht < r_base`, `nm_5ht ∈ [0, 1]`,
and `0 ≤ extra`, `restraintDecRate` stays strictly positive (`≥ r_base - g_5ht > 0`, `D2` live
oscillator) and strictly decreases as `nm_5ht` rises (extending deliberation pulses under conflict). -/
theorem restraintDecRate_pos_floor_and_monotone
    (r_base g_5ht nm1 nm2 extra : ℝ)
    (hg0 : 0 < g_5ht) (hfloor : g_5ht < r_base) (hex : 0 ≤ extra)
    (_h1 : 0 ≤ nm1 ∧ nm1 ≤ 1) (h2 : 0 ≤ nm2 ∧ nm2 ≤ 1) (hlt : nm1 < nm2) :
    0 < r_base - g_5ht ∧
      r_base - g_5ht ≤ restraintDecRate r_base g_5ht nm2 extra ∧
      restraintDecRate r_base g_5ht nm2 extra < restraintDecRate r_base g_5ht nm1 extra := by
  unfold restraintDecRate
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-! ## 5. Arousal-Gated Plasticity Floor (`arousalLrGate`) & Adaptation Override (`adaptDampedGuess`) -/

/-- Bounded arousal plasticity gate `clipVal 0 1 (lr_min + (1 - lr_min) * A)`. -/
def arousalLrGate (lr_min A : ℝ) : ℝ :=
  clipVal 0 1 (lr_min + (1 - lr_min) * A)

theorem arousalLrGate_bounds_and_monotone
    (lr_min A1 A2 : ℝ)
    (hl0 : 0 < lr_min) (hl1 : lr_min < 1)
    (hA1 : 0 ≤ A1) (hA2 : A2 ≤ 1) (hlt : A1 < A2) :
    lr_min ≤ arousalLrGate lr_min A1 ∧
      arousalLrGate lr_min A1 < arousalLrGate lr_min A2 ∧
      arousalLrGate lr_min A2 ≤ 1 := by
  unfold arousalLrGate clipVal
  have hv1_lo : 0 ≤ lr_min + (1 - lr_min) * A1 := by nlinarith
  have hv1_hi : lr_min + (1 - lr_min) * A1 ≤ 1 := by nlinarith
  have hv2_lo : 0 ≤ lr_min + (1 - lr_min) * A2 := by nlinarith
  have hv2_hi : lr_min + (1 - lr_min) * A2 ≤ 1 := by nlinarith
  rw [max_eq_left hv1_lo, min_eq_left hv1_hi, max_eq_left hv2_lo, min_eq_left hv2_hi]
  exact ⟨by nlinarith, by nlinarith, hv2_hi⟩

/-- Adaptation-damped valence guess `(1 - h_adapt) * v_guess`: vanishes at full boredom timeout
`h_adapt = 1`, escaping unconfirmed standing predictions (*David on the ladder*). -/
def adaptDampedGuess (h_adapt v_guess : ℝ) : ℝ :=
  (1 - h_adapt) * v_guess

theorem adaptDampedGuess_zero_at_timeout (v_guess : ℝ) :
    adaptDampedGuess 1 v_guess = 0 ∧ adaptDampedGuess 0 v_guess = v_guess := by
  unfold adaptDampedGuess
  constructor <;> ring

end
end Physis.Developmental
