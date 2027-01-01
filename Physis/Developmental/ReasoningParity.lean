import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant
import Physis.Developmental.BlindWorldContract

/-!
# Full Reasoning Function Parity Laws (`D1–D6` & `W1–W5`)

Machine-checked, `0 sorry` formalization of the six higher cognitive and reasoning laws unified into
the canonical portable `MindSpec` (`platform/ORGANISM_DYNAMICS_CONTRACT.md`):

1. **Multi-Pulse Deliberation Certainty (`simplexConcentration`):**
   - Smooth, `amax`-free Herfindahl concentration `∑_i π_i² - 1 / d = ∑_i (π_i - 1 / d)²` on the
     simplex: non-negative, bounded by `1 - 1 / d`, `0` at uniform uncertainty, and strictly
     invariant under `S_d` channel permutations (`permVec_simplexConcentration_invariant`).

2. **Dynamic `1..k` Hop Transitive Belief Propagation & Refractory Cycling:**
   - `beliefPropStep_mem_Icc`: bounded recurrent relational belief propagation in `[-1, 1]^d`.
   - `refractoryStep_strict_mono_act`: leaky refractory fatigue strictly penalizes active pool units.
   - `chainWaveStep_reaches_arbitrary_hop`: `1`-hop local coupling propagates strictly positive
     activation `(dt * w)^k > 0` across **arbitrary** hop depth `k : ℕ` (exceeding any fixed pool
     capacity `K_pool`).

3. **Multi-Step Dread-Pruned Counterfactual Rollouts (`Sim`) & Parked Fast Weights (`M_park`):**
   - `dreadDampedRolloutStep_mem_Icc` & `dreadDampedRolloutStep_lethal_contracts`: smooth hazard
     attenuation `1 - clipVal 0 1 dread` preserves rollout boxes and contracts lethal (`dread ≥ 1`)
     branches geometrically toward `0`.
   - `parkedOuterMemory_exact_relit` & `parkedMemory_perm_equivariant`: outer-product fast weights
     `g ⊗ k_tag` recover parent goal `g` via `M_park @ q = ⟨k_tag, q⟩ • g` after active working
     memory has been overwritten, commuting identically with `S_d`.

4. **Cue-Specific Rescorla-Wagner Latent Inhibition & Onset-Only Secondary TD (`P2`):**
   - `rescorlaWagnerStep_inactive_hazard_preserved`: unvisited hazards (`x_h = 0`) incur **exact `0`
     passive decay** across safe steps.
   - `rescorlaWagnerStep_self_cue_contracts`: safe steps (`u = 0`) contract self-cue fear by `1 - eta`.
   - `onsetSecondaryTD_standing_zero`: onset-difference TD `reluVal (v - v_prev)` vanishes identically
     (`0`) on constant standing thoughts, eliminating phantom neuromodulator mirages.

5. **Vygotskian Covert Re-Afference, Mute Separation & `D-25` Anti-Mirage (`P3`):**
   - `covertRehearsal_zero_utility_geometric_decay`: un-reinforced covert rehearsal (`0 ≤ γ < 1`)
     decays as `γ^t |r_0|`.
   - `muteNursery_zero_covert_reafference`: uncalibrated `W_reaff = 0` transmits identically `0`
     covert signal (`Twin_Mute_Nursery` control).

6. **Two-Timescale Sleep Consolidation & `S_{N_ctx}` Context-Keyed Episodic Recall:**
   - `sleepDistillStep_mem_Icc`, `sleepDistillStep_awake_frozen`, & `sleepDistillStep_contracts_to_fast`:
     sleep distillation preserves `[-B, B]`, stays frozen (`0` drift) when awake (`sleep_gate = 0`),
     and strictly contracts `|w_slow - w_fast|` during sated rest.
   - `contextSlotRecall_perm_invariant`: context-keyed associative recall is strictly invariant under
     slot permutations `σ ∈ S_{N_ctx}`.
-/

open scoped BigOperators

namespace Physis.Developmental

private lemma iter_succ_apply_outer {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    (f^[k + 1]) x = f ((f^[k]) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (f x), ← Function.iterate_succ_apply]

/-! ## 1. Smooth `S_d`-Invariant Simplex Concentration for Endogenous Deliberation Halting -/

/-- Smooth, `amax`-free quadratic simplex concentration `(∑_i π_i²) - 1 / d`. -/
noncomputable def simplexConcentration {d : ℕ} (pi : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (pi i) ^ 2) - 1 / (d : ℝ)

/-- Exact variance identity on the probability simplex (`∑_i π_i = 1`):
`simplexConcentration pi = ∑_i (π_i - 1 / d)²`. -/
theorem simplexConcentration_eq_sum_sq_dev {d : ℕ} [NeZero d]
    (pi : Fin d → ℝ) (hsum : ∑ i : Fin d, pi i = 1) :
    simplexConcentration pi = ∑ i : Fin d, (pi i - 1 / (d : ℝ)) ^ 2 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpt : ∀ i : Fin d,
      (pi i - 1 / (d : ℝ)) ^ 2 =
        (pi i) ^ 2 - (2 / (d : ℝ)) * pi i + (1 / (d : ℝ)) ^ 2 := fun _ => by ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold simplexConcentration
  field_simp [hd]
  ring

/-- `simplexConcentration` lies strictly in `[0, 1 - 1 / d]` across the entire probability simplex. -/
theorem simplexConcentration_bounds {d : ℕ} [NeZero d]
    (pi : Fin d → ℝ) (hnonneg : ∀ i, 0 ≤ pi i) (hsum : ∑ i : Fin d, pi i = 1) :
    0 ≤ simplexConcentration pi ∧ simplexConcentration pi ≤ 1 - 1 / (d : ℝ) := by
  constructor
  · rw [simplexConcentration_eq_sum_sq_dev pi hsum]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · unfold simplexConcentration
    have hsq_le : (∑ i : Fin d, (pi i) ^ 2) ≤ 1 := by
      calc
        (∑ i : Fin d, (pi i) ^ 2) ≤ ∑ i : Fin d, pi i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hle1 : pi i ≤ 1 := by
            rw [← hsum]
            exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
          calc
            (pi i) ^ 2 = pi i * pi i := sq (pi i)
            _ ≤ pi i * 1 := mul_le_mul_of_nonneg_left hle1 (hnonneg i)
            _ = pi i := mul_one (pi i)
        _ = 1 := hsum
    linarith

/-- Uniform uncertainty `π_i = 1 / d` yields exact `0` concentration. -/
theorem simplexConcentration_uniform_zero {d : ℕ} [NeZero d] :
    simplexConcentration (fun _ : Fin d => 1 / (d : ℝ)) = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold simplexConcentration
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd]
  ring

/-- `simplexConcentration` is strictly invariant under all `S_d` motor/channel permutations. -/
theorem permVec_simplexConcentration_invariant {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (pi : Fin d → ℝ) :
    simplexConcentration (permVec σ pi) = simplexConcentration pi := by
  unfold simplexConcentration permVec
  congr 1
  exact Fintype.sum_equiv σ.symm
    (fun i => (pi (σ.symm i)) ^ 2)
    (fun k => (pi k) ^ 2)
    (fun _ => rfl)

/-! ## 2. Dynamic `1..k` Hop Transitive Belief Propagation & Refractory Cycling -/

/-- Bounded recurrent relational belief propagation step `[-1, 1]^d → [-1, 1]^d`. -/
def beliefPropStep {d : ℕ} (dt lam : ℝ)
    (u anchor : Fin d → ℝ) (W_rel : Fin d → Fin d → ℝ) : Fin d → ℝ :=
  fun i =>
    leakyFieldStep dt lam (u i)
      (lam * clipVal (-1) 1 (anchor i + ∑ j : Fin d, W_rel i j * u j))

/-- `beliefPropStep` preserves `[-1, 1]^d` pointwise under explicit-Euler stability `dt * lam ≤ 1`. -/
theorem beliefPropStep_mem_Icc {d : ℕ} (dt lam : ℝ)
    (u anchor : Fin d → ℝ) (W_rel : Fin d → Fin d → ℝ)
    (hdt : 0 ≤ dt) (hlam : 0 < lam) (hstab : dt * lam ≤ 1)
    (hu : ∀ i : Fin d, -1 ≤ u i ∧ u i ≤ 1) :
    ∀ i : Fin d, -1 ≤ beliefPropStep dt lam u anchor W_rel i ∧
      beliefPropStep dt lam u anchor W_rel i ≤ 1 := by
  intro i
  unfold beliefPropStep
  have hclip := clipVal_mem_Icc (-1) 1 (anchor i + ∑ j : Fin d, W_rel i j * u j) (by norm_num)
  have hdr : |lam * clipVal (-1) 1 (anchor i + ∑ j : Fin d, W_rel i j * u j)| ≤ lam * 1 := by
    rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hclip) (le_of_lt hlam)
  exact abs_le.mp (leakyFieldStep_mem_Icc dt lam 1 (u i)
    (lam * clipVal (-1) 1 (anchor i + ∑ j : Fin d, W_rel i j * u j))
    hdt (le_of_lt hlam) hstab (abs_le.mpr (hu i)) hdr)

/-- Leaky refractory fatigue trace `r⁺ = (1 - dt * lam_r) r + dt * act`. -/
def refractoryStep (dt lam_r r act : ℝ) : ℝ :=
  leakyFieldStep dt lam_r r act

/-- Higher unit activation strictly increases refractory fatigue (driving cyclic handoff across pool
units when `0 < dt`). -/
theorem refractoryStep_strict_mono_act (dt lam_r r act₁ act₂ : ℝ)
    (hdt : 0 < dt) (hact : act₁ < act₂) :
    refractoryStep dt lam_r r act₁ < refractoryStep dt lam_r r act₂ := by
  unfold refractoryStep leakyFieldStep
  nlinarith

/-- Idealized 1D local transitive chain `0 → 1 → 2 → ...` driven solely by `1`-hop neighbor coupling
`w > 0`. -/
def chainWaveStep (dt lam w : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 - dt * lam) * u 0
  | k + 1 => (1 - dt * lam) * u (k + 1) + dt * w * u k

private lemma chainWaveStep_iter_nonneg (dt lam w : ℝ)
    (hdt : 0 ≤ dt) (hstab : dt * lam ≤ 1) (hw : 0 ≤ w)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (t : ℕ) :
    ∀ n, 0 ≤ ((chainWaveStep dt lam w)^[t] u) n := by
  induction t generalizing u with
  | zero => exact hu
  | succ m ih =>
    intro n
    rw [Function.iterate_succ_apply]
    refine ih (chainWaveStep dt lam w u) (fun j => ?_) n
    cases j with
    | zero =>
      unfold chainWaveStep
      exact mul_nonneg (by linarith) (hu 0)
    | succ r =>
      unfold chainWaveStep
      exact add_nonneg (mul_nonneg (by linarith) (hu (r + 1)))
        (mul_nonneg (mul_nonneg hdt hw) (hu r))

/-- **Unbounded Multi-Hop Transitive Chaining (`RP-02`):** From a `1`-hop local coupling `w > 0`
and impulse source at `0`, `k` recurrent pulses propagate at least `(dt * w)^k > 0` activation to
hop depth `k` for **every** `k : ℕ` (including `k > K_pool`). -/
theorem chainWaveStep_reaches_arbitrary_hop (dt lam w : ℝ)
    (hdt : 0 < dt) (hstab : dt * lam ≤ 1) (hw : 0 < w) (k : ℕ) :
    let u0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    (dt * w) ^ k ≤ ((chainWaveStep dt lam w)^[k] u0) k ∧
      0 < ((chainWaveStep dt lam w)^[k] u0) k := by
  dsimp only
  set u0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hu0_nonneg : ∀ n, 0 ≤ u0 n := fun n => by
    dsimp [u0]
    split_ifs <;> norm_num
  have hbound : (dt * w) ^ k ≤ ((chainWaveStep dt lam w)^[k] u0) k := by
    induction k with
    | zero =>
      dsimp [u0]
      norm_num
    | succ m ih =>
      rw [iter_succ_apply_outer]
      change (dt * w) ^ (m + 1) ≤
        (1 - dt * lam) * ((chainWaveStep dt lam w)^[m] u0) (m + 1) +
          dt * w * ((chainWaveStep dt lam w)^[m] u0) m
      have hprev_nonneg : 0 ≤ ((chainWaveStep dt lam w)^[m] u0) (m + 1) :=
        chainWaveStep_iter_nonneg dt lam w (le_of_lt hdt) hstab (le_of_lt hw) u0 hu0_nonneg m (m + 1)
      have hterm1 : 0 ≤ (1 - dt * lam) * ((chainWaveStep dt lam w)^[m] u0) (m + 1) :=
        mul_nonneg (by linarith) hprev_nonneg
      have hterm2 : (dt * w) ^ (m + 1) ≤ dt * w * ((chainWaveStep dt lam w)^[m] u0) m := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (le_of_lt (mul_pos hdt hw))
      linarith
  exact ⟨hbound, lt_of_lt_of_le (pow_pos (mul_pos hdt hw) k) hbound⟩

/-! ## 3. Multi-Step Dread-Pruned Counterfactual Rollout & Activity-Silent `M_park` Retrieval -/

/-- Dread-damped counterfactual rollout step attenuating `next_pred` smoothly by `1 - clipVal 0 1 dread`. -/
def dreadDampedRolloutStep (dt lam_c c next_pred dread : ℝ) : ℝ :=
  leakyFieldStep dt lam_c c ((1 - clipVal 0 1 dread) * next_pred)

/-- `dreadDampedRolloutStep` preserves `[-B, B]` for any `dread : ℝ` whenever `|next_pred| ≤ lam_c * B`. -/
theorem dreadDampedRolloutStep_mem_Icc (dt lam_c B c next_pred dread : ℝ)
    (hdt : 0 ≤ dt) (hlam : 0 ≤ lam_c) (hstab : dt * lam_c ≤ 1)
    (hc : -B ≤ c ∧ c ≤ B) (hpred : |next_pred| ≤ lam_c * B) :
    -B ≤ dreadDampedRolloutStep dt lam_c c next_pred dread ∧
      dreadDampedRolloutStep dt lam_c c next_pred dread ≤ B := by
  unfold dreadDampedRolloutStep
  have hcl := clipVal_mem_Icc 0 1 dread (by norm_num)
  have hw0 : 0 ≤ 1 - clipVal 0 1 dread := by linarith
  have hw1 : 1 - clipVal 0 1 dread ≤ 1 := by linarith
  have hdr : |(1 - clipVal 0 1 dread) * next_pred| ≤ lam_c * B := by
    rw [abs_mul, abs_of_nonneg hw0]
    calc
      (1 - clipVal 0 1 dread) * |next_pred| ≤ 1 * |next_pred| :=
        mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ = |next_pred| := one_mul _
      _ ≤ lam_c * B := hpred
  exact abs_le.mp (leakyFieldStep_mem_Icc dt lam_c B c ((1 - clipVal 0 1 dread) * next_pred)
    hdt hlam hstab (abs_le.mpr hc) hdr)

/-- Lethal predicted hazard (`1 ≤ dread`) zeroes the forward rollout drive identically, contracting
the hazardous counterfactual branch at rate `1 - dt * lam_c`. -/
theorem dreadDampedRolloutStep_lethal_contracts (dt lam_c c next_pred dread : ℝ)
    (hdread : 1 ≤ dread) :
    dreadDampedRolloutStep dt lam_c c next_pred dread = (1 - dt * lam_c) * c := by
  unfold dreadDampedRolloutStep leakyFieldStep clipVal
  have hcl : min (max dread 0) 1 = 1 := min_eq_right (le_trans hdread (le_max_left dread 0))
  rw [hcl]
  ring

/-- Associative fast-weight retrieval `M_park @ q` for outer-product binding `g ⊗ k_tag` recovers
`⟨k_tag, q⟩ • g` along the exact parent goal direction `g` even after active working memory was erased. -/
theorem parkedOuterMemory_exact_relit {d : ℕ} (g k_tag q : Fin d → ℝ) :
    (fun i : Fin d => ∑ j : Fin d, (g i * k_tag j) * q j) =
      fun i : Fin d => (∑ j : Fin d, k_tag j * q j) * g i := by
  funext i
  have hpt : ∀ j : Fin d, (g i * k_tag j) * q j = g i * (k_tag j * q j) := fun _ => by ring
  simp_rw [hpt, ← Finset.mul_sum]
  ring

/-- `M_park @ q` commutes identically with latent bus permutations `σ ∈ S_d`. -/
theorem parkedMemory_perm_equivariant {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (M : Fin d → Fin d → ℝ) (q : Fin d → ℝ) :
    (fun i : Fin d => ∑ j : Fin d, permMat σ σ M i j * permVec σ q j) =
      permVec σ (fun i : Fin d => ∑ j : Fin d, M i j * q j) :=
  permMat_matvec_equivariant σ σ M q

/-! ## 4. Cue-Specific Rescorla-Wagner Latent Inhibition & Onset-Only Secondary TD (`P2`) -/

/-- Cue-specific error-correcting Rescorla-Wagner update `w_i⁺ = w_i + eta * (u - ⟨w, x⟩) * x_i`. -/
def rescorlaWagnerStep {d : ℕ} (eta u : ℝ) (w x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => w i + eta * (u - ∑ j : Fin d, w j * x j) * x i

/-- **Zero Passive Hazard Amnesia (`RP-04a`):** Any cue `h` absent on the current step (`x h = 0`,
e.g. an avoided hazard during safe foraging) suffers **zero** passive decay. -/
theorem rescorlaWagnerStep_inactive_hazard_preserved {d : ℕ}
    (eta u : ℝ) (w x : Fin d → ℝ) (h : Fin d) (hx : x h = 0) :
    rescorlaWagnerStep eta u w x h = w h := by
  unfold rescorlaWagnerStep
  rw [hx, mul_zero, add_zero]

/-- **Self-Cue Latent Inhibition (`RP-04b`):** On a safe step (`u = 0`) where only self-cue `s` is
present (`x = e_s`), `w_s` contracts by `1 - eta` (`w_s → 0` for `0 < eta < 1`). -/
theorem rescorlaWagnerStep_self_cue_contracts {d : ℕ}
    (eta : ℝ) (w : Fin d → ℝ) (s : Fin d) :
    rescorlaWagnerStep eta 0 w (fun j => if j = s then 1 else 0) s = (1 - eta) * w s := by
  unfold rescorlaWagnerStep
  have hsum : (∑ j : Fin d, w j * (if j = s then (1 : ℝ) else 0)) = w s := by
    have hite : ∀ j : Fin d, w j * (if j = s then (1 : ℝ) else 0) = if j = s then w j else 0 := by
      intro j
      split_ifs <;> ring
    simp_rw [hite]
    simp
  rw [hsum]
  dsimp only
  rw [if_pos rfl]
  ring

/-- Onset-difference secondary neuromodulator burst `reluVal (v_now - v_prev)`. -/
def onsetSecondaryTD (v_now v_prev : ℝ) : ℝ :=
  reluVal (v_now - v_prev)

/-- **Zero Standing-Thought DC Mirage (`RP-04c`):** Any constant standing representation `v_now = v`
emits identically `0` secondary TD burst. -/
theorem onsetSecondaryTD_standing_zero (v : ℝ) :
    onsetSecondaryTD v v = 0 := by
  unfold onsetSecondaryTD reluVal
  simp

/-! ## 5. Vygotskian Covert Re-Afference, Mute Separation & `D-25` Anti-Mirage (`P3`) -/

/-- **`D-25` Contractive Anti-Mirage (`RP-05a`):** Un-reinforced covert rehearsal (`0 ≤ γ`) satisfies
`|(r ↦ γ * r)^[t] r_0| = γ^t * |r_0|`, decaying geometrically to `0` whenever `γ < 1`. -/
theorem covertRehearsal_zero_utility_geometric_decay (gamma r0 : ℝ)
    (hg0 : 0 ≤ gamma) (t : ℕ) :
    |((fun r : ℝ => gamma * r)^[t] r0)| = gamma ^ t * |r0| := by
  have hit : ((fun r : ℝ => gamma * r)^[t] r0) = gamma ^ t * r0 := by
    induction t with
    | zero => simp
    | succ n ih =>
      rw [iter_succ_apply_outer, ih]
      ring
  rw [hit, abs_mul, abs_of_nonneg (pow_nonneg hg0 t)]

/-- **Mute-Nursery Zero Covert Signal (`RP-05b`):** When overt vocalization never calibrated
`W_reaff` (`W_reaff = 0`), covert inner speech transmits identically `0` across all channels. -/
theorem muteNursery_zero_covert_reafference {K : ℕ} (a_voc : Fin K → ℝ) :
    (fun _i : Fin K => ∑ j : Fin K, (0 : ℝ) * a_voc j) = fun _ => 0 := by
  funext _i
  simp

/-! ## 6. Two-Timescale Sleep Consolidation & `S_{N_ctx}` Context-Keyed Recall -/

/-- Two-timescale sleep distillation step
`w_slow⁺ = (1 - dt * lam_slow * sleep_gate) w_slow + (dt * lam_slow * sleep_gate) w_fast`. -/
def sleepDistillStep (dt lam_slow w_slow sleep_gate w_fast : ℝ) : ℝ :=
  (1 - dt * lam_slow * sleep_gate) * w_slow + (dt * lam_slow * sleep_gate) * w_fast

/-- `sleepDistillStep` preserves `[-B, B]` for all `w_slow, w_fast ∈ [-B, B]` whenever
`0 ≤ sleep_gate ≤ 1` and `0 ≤ dt * lam_slow ≤ 1`. -/
theorem sleepDistillStep_mem_Icc (dt lam_slow B w_slow sleep_gate w_fast : ℝ)
    (hdt : 0 ≤ dt) (hlam : 0 ≤ lam_slow) (hstab : dt * lam_slow ≤ 1)
    (hg0 : 0 ≤ sleep_gate) (hg1 : sleep_gate ≤ 1)
    (hs : -B ≤ w_slow ∧ w_slow ≤ B) (hf : -B ≤ w_fast ∧ w_fast ≤ B) :
    -B ≤ sleepDistillStep dt lam_slow w_slow sleep_gate w_fast ∧
      sleepDistillStep dt lam_slow w_slow sleep_gate w_fast ≤ B := by
  unfold sleepDistillStep
  set α : ℝ := dt * lam_slow * sleep_gate
  have hα0 : 0 ≤ α := mul_nonneg (mul_nonneg hdt hlam) hg0
  have hα1 : α ≤ 1 := by
    dsimp [α]
    calc
      dt * lam_slow * sleep_gate ≤ dt * lam_slow * 1 :=
        mul_le_mul_of_nonneg_left hg1 (mul_nonneg hdt hlam)
      _ = dt * lam_slow := mul_one _
      _ ≤ 1 := hstab
  have hc : 0 ≤ 1 - α := by linarith
  constructor <;> nlinarith [hs.1, hs.2, hf.1, hf.2]

/-- During wakefulness (`sleep_gate = 0`), slow consolidated weights incur **zero** drift or
interference (`w_slow⁺ = w_slow`). -/
theorem sleepDistillStep_awake_frozen (dt lam_slow w_slow w_fast : ℝ) :
    sleepDistillStep dt lam_slow w_slow 0 w_fast = w_slow := by
  unfold sleepDistillStep
  ring

/-- During sleep (`0 ≤ dt * lam_slow * sleep_gate ≤ 1`), `w_slow` contracts toward `w_fast` by exact
factor `1 - dt * lam_slow * sleep_gate`. -/
theorem sleepDistillStep_contracts_to_fast (dt lam_slow w_slow sleep_gate w_fast : ℝ)
    (hα1 : dt * lam_slow * sleep_gate ≤ 1) :
    |sleepDistillStep dt lam_slow w_slow sleep_gate w_fast - w_fast| =
      (1 - dt * lam_slow * sleep_gate) * |w_slow - w_fast| := by
  unfold sleepDistillStep
  have hdiff :
      (1 - dt * lam_slow * sleep_gate) * w_slow + dt * lam_slow * sleep_gate * w_fast - w_fast =
        (1 - dt * lam_slow * sleep_gate) * (w_slow - w_fast) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]

/-- Context-keyed associative slot recall is strictly invariant under slot permutations `σ ∈ S_{N_ctx}`. -/
theorem contextSlotRecall_perm_invariant {N_ctx d_lat d_out : ℕ}
    (σ : Equiv.Perm (Fin N_ctx))
    (K_ctx : Fin N_ctx → Fin d_lat → ℝ)
    (V_ctx : Fin N_ctx → Fin d_out → ℝ)
    (q : Fin d_lat → ℝ)
    (matchFn : (Fin d_lat → ℝ) → (Fin d_lat → ℝ) → ℝ) :
    (fun i : Fin d_out =>
      ∑ c : Fin N_ctx, matchFn (K_ctx (σ.symm c)) q * V_ctx (σ.symm c) i) =
    (fun i : Fin d_out =>
      ∑ c : Fin N_ctx, matchFn (K_ctx c) q * V_ctx c i) := by
  funext i
  exact Fintype.sum_equiv σ.symm
    (fun c => matchFn (K_ctx (σ.symm c)) q * V_ctx (σ.symm c) i)
    (fun c => matchFn (K_ctx c) q * V_ctx c i)
    (fun _ => rfl)

end Physis.Developmental
