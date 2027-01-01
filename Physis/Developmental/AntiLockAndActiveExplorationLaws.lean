import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil

/-!
# Striatal D1/D2 Go/NoGo Extinction, Reward-Shielded Motor Habituation, Contingency-Gated Spinal Plasticity & Moving `W4` Symmetry Tape (`C66`)

Machine-checked, `0 sorry` formalization of the dynamical anti-lock and exploration laws curing
simplex-corner punishment blindness, pre-reward spinal self-capture, barren-cell motor perseveration,
and sub-threshold `W4` locomotion test blindness (`platform/ORGANISM_AND_WORLD_GUIDE.md`,
`physis_dynamics/{portable_mind,world_contract}.py`):

1. **Striatal D1/D2 Go/NoGo Outcome Plasticity vs. Simplex-Corner REINFORCE Blindness
   (`d1d2GoNoGoDrive`, `d1d2GoNoGoDrive_mem_Icc_and_breaks_corner_lock`,
   `permVec_d1d2GoNoGoDrive_equivariant`):**
   - Classical centered REINFORCE `F * (a - π)` vanishes identically (`F * (1 - 1) = 0`) whenever a
     habit saturates a simplex corner (`π = 1, a = 1`), making saturated habits completely blind to
     negative punishment `F < 0`.
   - Striatal D1/D2 Go/NoGo drive `d1d2GoNoGoDrive F e a = reluVal F * e - reluVal (-F) * a`
     preserves the exact `[-M, M]` box of `F ∈ [-M, M]` (`0` box inflation), reduces identically to
     centered surprise `F * e` on rewards (`F ≥ 0`), delivers full negative extinction `F < 0` on an
     executed corner habit (`e = 0, a = 1`), and commutes (`0` residual) with `S_n` motor
     permutations (`D4`).

2. **Bounded Habit Logit, Reward-Shielded Motor Habituation & Prefrontal Dread Veto
   (`rewardShieldedLogit`, `rewardShieldedHabituation_win_stay_and_barren_shift`):**
   - `rewardShieldedLogit z0 h_pol s_rew r_hab Hmax g_hab = z0 + clipVal (-Hmax) Hmax h_pol - g_hab * (1 - clipVal 0 1 s_rew) * r_hab`
     enforces zero habituation penalty while food/reward is actively arriving (`1 ≤ s_rew`,
     **win-stay**), strictly demotes an unrewarded repeated action below baseline `z0` on barren
     cells (`s_rew ≤ 0, h_pol ≤ 0, r_hab = 1`, **barren-shift**), and guarantees that any prefrontal
     counterfactual dread veto `v_cf > Hmax` strictly overrides even arbitrarily large consolidated
     policy weights `h_pol`.

3. **Contingency-Gated Spinal Synergy vs. Pre-Reward Unconditional Oja Self-Capture
   (`contingencyGatedSpinalDrive`, `contingencyGatedMotorOja_zero_at_sensory_stasis`):**
   - Under sensory stasis (`s_cont = 0`) and neutral valence (`F = 0`), `contingencyGatedSpinalDrive`
     vanishes identically (`= 0`), preventing pre-reward noise draws from welding all cortical
     action columns onto a single motor wire, whereas ungated `+1 * dec_oja` produces strictly
     positive spurious capture (`> 0`).

4. **Super-Threshold Moving `W4` Symmetry Tape (`movingW4Amplitude`,
   `movingW4Tape_crosses_locomotion_threshold_vs_subthreshold_blindness`):**
   - Proves that sub-threshold amplitude `(0 + 1)/(K + 2) < 1/2` fails to cross the `1/2`
     locomotion threshold for all `K ≥ 1`, whereas `movingW4Amplitude K m = 3/4 + (m + 1)/(8 * (K + 1))`
     strictly exceeds `1/2` on every channel `m < K` while keeping all `K` channel amplitudes
     pairwise distinct.
-/

namespace Physis.Developmental

/-! ## 1. Striatal D1/D2 Go/NoGo Plasticity & `S_n` Equivariance -/

/-- Asymmetric striatal D1 (centered Go surprise `reluVal F * e`) minus D2 (executed NoGo
extinction `reluVal (-F) * a`) synaptic outcome drive. -/
def d1d2GoNoGoDrive (F e a : ℝ) : ℝ :=
  reluVal F * e - reluVal (-F) * a

/-- **D1/D2 Go/NoGo Box Preservation, Reward Equivalence & Simplex-Corner Extinction Law:**
For `F ∈ [-M, M]`, `e ∈ [-1, 1]`, and `a ∈ [-1, 1]` (covering both raw `[0, 1]` action traces and
zero-sum competitive NoGo traces `e_nogo = (e + (a_trace - (1/K) ∑ a_trace)) / 2 ∈ [-1, 1]`):
1. `d1d2GoNoGoDrive F e a ∈ [-M, M]` (`0` box expansion over `F * e`);
2. For `0 ≤ F`, `d1d2GoNoGoDrive F e a = F * e` (exact agreement with centered REINFORCE on reward);
3. At a saturated habit corner (`π = 1, a_raw = 1 ⟹ e = 0`) under aversive punishment `F < 0`, centered
   REINFORCE vanishes (`F * (1 - 1) = 0`), whereas `d1d2GoNoGoDrive F 0 1 = F < 0` extinguishes. -/
theorem d1d2GoNoGoDrive_mem_Icc_and_breaks_corner_lock
    (F e a M : ℝ) (_hM : 0 ≤ M) (hF : -M ≤ F ∧ F ≤ M)
    (he : -1 ≤ e ∧ e ≤ 1) (ha : -1 ≤ a ∧ a ≤ 1) :
    (-M ≤ d1d2GoNoGoDrive F e a ∧ d1d2GoNoGoDrive F e a ≤ M) ∧
      (0 ≤ F → d1d2GoNoGoDrive F e a = F * e) ∧
      (F < 0 → F * ((1 : ℝ) - 1) = 0 ∧ d1d2GoNoGoDrive F 0 1 = F) := by
  unfold d1d2GoNoGoDrive reluVal
  rcases le_total 0 F with hF0 | hF0
  · have hp : max F 0 = F := max_eq_left hF0
    have hn : max (-F) 0 = 0 := max_eq_right (by linarith)
    rw [hp, hn]
    refine ⟨⟨by nlinarith [hF.2, he.1], by nlinarith [hF.2, he.2]⟩, ?_, ?_⟩
    · intro _; ring
    · intro hlt; linarith
  · have hp : max F 0 = 0 := max_eq_right hF0
    have hn : max (-F) 0 = -F := max_eq_left (by linarith)
    rw [hp, hn]
    refine ⟨⟨by nlinarith [hF.1, hF0, ha.2], by nlinarith [hF.1, hF0, ha.1]⟩, ?_, ?_⟩
    · intro hge
      have hzero : F = 0 := le_antisymm hF0 hge
      subst hzero; ring
    · intro _
      constructor <;> ring

/-- **Port-Blind `S_n` Permutation Equivariance of `d1d2GoNoGoDrive` (`D4`):**
Vectorized D1/D2 Go/NoGo plasticity commutes identically (`0` residual) with every action/motor
wire permutation `σ ∈ S_n`. -/
theorem permVec_d1d2GoNoGoDrive_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : ℝ) (e a : Fin n → ℝ) :
    (fun i => d1d2GoNoGoDrive F (permVec σ e i) (permVec σ a i)) =
      permVec σ (fun i => d1d2GoNoGoDrive F (e i) (a i)) := by
  funext i
  unfold permVec d1d2GoNoGoDrive
  rfl

/-! ## 2. Bounded Habit Logit, Reward-Shielded Habituation & Prefrontal Dread Veto -/

/-- Bounded habitual policy logit combined with reward-shielded repetition habituation. -/
def rewardShieldedLogit (z0 h_pol s_rew r_hab Hmax g_hab : ℝ) : ℝ :=
  z0 + clipVal (-Hmax) Hmax h_pol - g_hab * (1 - clipVal 0 1 s_rew) * r_hab

/-- **Reward-Shielded Win-Stay / Barren-Shift & Prefrontal Dread Veto Law:**
1. **Win-Stay (`1 ≤ s_rew`):** Active reward completely shields the action from habituation drag;
2. **Barren-Shift (`s_rew ≤ 0, h_pol ≤ 0, r_hab = 1`):** Unrewarded repetition strictly depresses
   the repeated action below resting baseline `z0`, forcing exploratory motor switching;
3. **Prefrontal Veto (`Hmax < v_cf`):** Bounding the habitual logit by `Hmax` guarantees that
   counterfactual dread `v_cf > Hmax` strictly overrides arbitrarily strong habits `h_pol`. -/
theorem rewardShieldedHabituation_win_stay_and_barren_shift
    (z0 h_pol s_rew r_hab Hmax g_hab v_cf : ℝ) (hH : 0 ≤ Hmax) (hg : 0 < g_hab) :
    (1 ≤ s_rew →
      rewardShieldedLogit z0 h_pol s_rew r_hab Hmax g_hab = z0 + clipVal (-Hmax) Hmax h_pol) ∧
    (s_rew ≤ 0 → h_pol ≤ 0 → r_hab = 1 →
      rewardShieldedLogit z0 h_pol s_rew r_hab Hmax g_hab < z0) ∧
    (Hmax < v_cf → z0 + clipVal (-Hmax) Hmax h_pol - v_cf < z0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    unfold rewardShieldedLogit clipVal
    have hmax1 : max s_rew 0 = s_rew := max_eq_left (by linarith)
    have hmin1 : min s_rew 1 = 1 := min_eq_right hs
    rw [hmax1, hmin1]
    ring
  · intro hs hh hr
    unfold rewardShieldedLogit
    have hclip_s : clipVal 0 1 s_rew = 0 := by
      unfold clipVal
      rw [max_eq_right hs, min_eq_left (by norm_num)]
    have hclip_h : clipVal (-Hmax) Hmax h_pol ≤ 0 := by
      unfold clipVal
      exact le_trans (min_le_left _ _) (max_le hh (by linarith))
    rw [hclip_s, hr]
    linarith
  · intro hv
    have hc := (clipVal_mem_Icc (-Hmax) Hmax h_pol (by linarith)).2
    linarith

/-! ## 3. Contingency-Gated Spinal Synergy vs. Pre-Reward Unconditional Self-Capture -/

/-- Contingency- and D1/D2-outcome-gated spinal decoder drive. -/
def contingencyGatedSpinalDrive (s_cont dec_oja F e_mot y_mot : ℝ) : ℝ :=
  s_cont * dec_oja + d1d2GoNoGoDrive F e_mot y_mot

/-- **Zero-Stasis Spinal Neutrality vs. Ungated Self-Capture Adversary:**
When sensory contingency `s_cont = 0` and valence `F = 0`, `contingencyGatedSpinalDrive` equals `0`
identically (zero spurious pre-reward motor capture), whereas ungated `+1 * dec_oja` (`dec_oja > 0`)
produces strictly positive self-reinforcement on the first random motor draw. -/
theorem contingencyGatedMotorOja_zero_at_sensory_stasis
    (dec_oja e_mot y_mot : ℝ) (hd : 0 < dec_oja) :
    contingencyGatedSpinalDrive 0 dec_oja 0 e_mot y_mot = 0 ∧
      0 < (1 : ℝ) * dec_oja + d1d2GoNoGoDrive 0 e_mot y_mot := by
  unfold contingencyGatedSpinalDrive d1d2GoNoGoDrive reluVal
  norm_num
  exact hd

/-! ## 4. Super-Threshold Moving `W4` Symmetry Tape -/

/-- Rational `W4` test amplitude on channel `m` of `K` motors: strictly above `1/2` and distinct. -/
def movingW4Amplitude (K m : ℕ) : ℚ :=
  (3 : ℚ) / 4 + (m + 1 : ℚ) / (8 * (K + 1))

/-- **Moving `W4` Threshold Crossing & Channel Distinctness vs. Sub-Threshold Blindness (`W4`):**
For every `K ≥ 1` and `m1, m2 < K`:
1. Sub-threshold amplitude `(0 + 1)/(K + 2) < 1/2` fails to trigger `≥ 1/2` locomotion/turning;
2. `movingW4Amplitude K m1 > 1/2` triggers locomotion/turning/acting across every channel;
3. `movingW4Amplitude K m1 = movingW4Amplitude K m2 → m1 = m2` (no two motor wires alias). -/
theorem movingW4Tape_crosses_locomotion_threshold_vs_subthreshold_blindness
    (K m1 m2 : ℕ) (hK : 1 ≤ K) (_hm1 : m1 < K) (_hm2 : m2 < K) :
    ((0 + 1 : ℚ) / (K + 2) < 1 / 2) ∧
      (1 / 2 < movingW4Amplitude K m1) ∧
      (movingW4Amplitude K m1 = movingW4Amplitude K m2 → m1 = m2) := by
  have hKq : (1 : ℚ) ≤ (K : ℚ) := Nat.one_le_cast.mpr hK
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · unfold movingW4Amplitude
    have hpos : (0 : ℚ) < (m1 + 1 : ℚ) / (8 * (K + 1)) := by positivity
    linarith
  · unfold movingW4Amplitude
    intro heq
    have hdiv : (m1 + 1 : ℚ) / (8 * (K + 1)) = (m2 + 1 : ℚ) / (8 * (K + 1)) := by linarith
    have hden : (8 * ((K : ℚ) + 1)) ≠ 0 := by positivity
    have hnum : (m1 : ℚ) + 1 = (m2 : ℚ) + 1 := (div_left_inj' hden).mp hdiv
    have hcast : (m1 : ℚ) = (m2 : ℚ) := by linarith
    exact Nat.cast_inj.mp hcast

end Physis.Developmental
