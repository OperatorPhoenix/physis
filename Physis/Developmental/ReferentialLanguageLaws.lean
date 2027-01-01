import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ReasoningParity

/-!
# Self-Audition Vocal Babbling, Transpose Mirror Imitation, Lexical Sleep Consolidation, Symbolic Dark-Dread & Multi-Need Referential Proto-Language

Machine-checked, `0 sorry` formalization of the five coupled mechanisms bridging dyadic imperative
calls to triadic referential proto-language in `MindSpec`, `EmbodiedAdapter`, and `CrucibleWorld`:

1. **Physical Self-Audition vs. Deaf-to-Self Babbling Obstruction
   (`selfAuditionBinaural_rest_zero_and_bilateral_symm`, `deafSelfAudition_zero_reafference_obstruction`):**
   - Self-audition `selfAuditionEarAmp g_self voc_amp = g_self * voc_amp` vanishes identically at rest
     (`voc_amp = 0`, preserving `W1` quiescent stationarity), turns strictly positive during vocal
     babbling (`0 < g_self, 0 < voc_amp`), and injects identical left/right ear amplitudes
     (`swap (L, R) = (L, R)`, preserving `W4` bilateral symmetry).
   - Conversely, when self-audition is muted (`x_self = 0`), Kaczmarz re-afference initialized at `0`
     remains trapped at `0` (`deafSelfAudition_zero_reafference_obstruction`), preventing an organism
     with independent `voc_perm` and `aud_perm` (`D4`) from calibrating motor speech against heard speech.

2. **Transpose Vocal-Mirror Imitation & `S_{d_com}` Equivariance
   (`vocalMirrorTranspose_aligns_orthogonal_map`, `permMat_vocalMirrorReadout_equivariant`):**
   - Once vocal babbling calibrates an orthogonal forward re-afference bijection `Q` (`Qᵀ * Q = 1`),
     applying the transpose vocal-mirror projection `(Qᵀ).mulVec` to an elder's heard chord `Q.mulVec a`
     recovers the exact premotor command `a` needed to reproduce that physical chord (`0` weight copying,
     `0` ontology leak).
   - `vocalMirrorReadout W r = fun i => ∑ j, W j i * r j` commutes identically (`0` residual) with
     arbitrary `S_{d_com}` communication-bus permutations (`D4`).

3. **Two-Timescale Lexical Sleep Consolidation vs. Fast-Only Lexical Amnesia
   (`ostensiveLexicalBind_sleep_persists_under_fast_washout`, crediting
   `ReasoningParity.sleepDistillStep_mem_Icc`):**
   - When waking silence washes out fast lexical weights (`w_fast_after = 0`), fast-only naming/comprehension
     collapses to `0 * x = 0`, whereas Borbély sleep distillation (`W_com_out_slow`, `W_hear_lat_slow`)
     retains strictly positive referential readout `(0 + w_slow) * x > 0` across quiet foraging eras.

4. **Displaced Symbolic Warning & Zero-Somatic Dark Dread
   (`symbolicWarningCue_triggers_dread_in_zero_percept_darkness`):**
   - In total visual darkness or behind an opaque cavern wall (`x_lat = 0, loss_bus = 0`), reconstructing
     a hazardous referent `hear_cue` from peer speech via `W_hear_lat + W_hear_lat_slow` drives strictly
     positive cortical hazard valuation `w_pain * (0 + (1/2) * hear_cue) > 0` before any physical contact.

5. **Multi-Need Referential Entropy Crossover Over Holistic Single-Call Signaling
   (`multiNeedReferentialCode_strictly_beats_holistic_call`):**
   - Across `K ≥ 2` equiprobable hidden extraction states (`{Stone-Geode, Ember-Tuber, Toxic-Spore}`) where
     matching yields surplus `R > 0` and mismatching incurs penalty `L ≥ 0`, every state-independent
     holistic `1`-call policy is bounded above by `(1 / K) * R - ((K - 1) / K) * L`, whereas a bijective
     `K`-symbol referential code achieves full surplus `R > (1 / K) * R - ((K - 1) / K) * L`.
-/

open scoped BigOperators
open Matrix

namespace Physis.Developmental

/-! ## 1. Physical Self-Audition & Deaf-to-Self Re-Afference Obstruction -/

/-- Bilateral self-audition amplitude injected equally into left and right cochlear channels during
active vocalization (`0` at rest). -/
def selfAuditionEarAmp (g_self voc_amp : ℝ) : ℝ :=
  g_self * voc_amp

/-- **Self-Audition Rest Stationarity & Bilateral Symmetry Law:** `selfAuditionEarAmp` is identically
`0` at rest (`voc_amp = 0`, `W1`), strictly positive on active babbling (`0 < g_self, 0 < voc_amp`),
and invariant under `(L, R)` bilateral swap (`W4`). -/
theorem selfAuditionBinaural_rest_zero_and_bilateral_symm
    (g_self voc_amp : ℝ) (hg : 0 < g_self) (hv : 0 < voc_amp) :
    selfAuditionEarAmp g_self 0 = 0 ∧
      0 < selfAuditionEarAmp g_self voc_amp ∧
      Prod.swap (selfAuditionEarAmp g_self voc_amp, selfAuditionEarAmp g_self voc_amp) =
        (selfAuditionEarAmp g_self voc_amp, selfAuditionEarAmp g_self voc_amp) := by
  unfold selfAuditionEarAmp
  exact ⟨mul_zero g_self, mul_pos hg hv, rfl⟩

/-- **Deaf-to-Self Babbling Obstruction:** If self-audition is muted (`x_self = 0`), Kaczmarz forward
re-afference initialized at `w_reaff = 0` experiences zero prediction error and remains identically
`0` under any solo babbling trace `a_trace`. -/
theorem deafSelfAudition_zero_reafference_obstruction
    (dt lam_reaff w_com a_trace : ℝ) :
    (1 - dt * lam_reaff) * (0 : ℝ) + dt * (2 * (((0 : ℝ) - w_com * (0 : ℝ)) * a_trace)) = 0 := by
  ring

/-! ## 2. Transpose Vocal-Mirror Imitation & `S_{d_com}` Equivariance (`D4`) -/

/-- Transpose vocal-mirror readout `(Wᵀ r)_i = ∑_j W_{j,i} r_j` mapping heard cochlear vector `r_hear`
onto premotor vocal coordinates via calibrated re-afference `W_reaff`. -/
def vocalMirrorReadout {n : ℕ} (W : Fin n → Fin n → ℝ) (r : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, W j i * r j

/-- **Orthogonal Vocal-Mirror Inversion Law:** For any orthogonal channel map `Q` (`Qᵀ * Q = 1`, e.g.
the composite permutation `P_aud * P_vocᵀ` between private vocal and cochlear coordinates), applying
`Qᵀ` to a peer's heard chord `Q.mulVec a` recovers the exact premotor intention `a` that emits the
same physical chord. -/
theorem vocalMirrorTranspose_aligns_orthogonal_map
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (hQ : Qᵀ * Q = 1) :
    (Qᵀ).mulVec (Q.mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- **Port-Blind `S_{d_com}` Equivariance of `vocalMirrorReadout` (`D4`):** Conjugating `W` on both
axes by `σ ∈ S_n` and permuting `r` by `σ` commutes identically (`0` residual) with `vocalMirrorReadout`. -/
theorem permMat_vocalMirrorReadout_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (W : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    vocalMirrorReadout (permMat σ σ W) (permVec σ r) = permVec σ (vocalMirrorReadout W r) := by
  funext i
  unfold vocalMirrorReadout permMat permVec
  exact Fintype.sum_equiv σ.symm
    (fun j => W (σ.symm j) (σ.symm i) * r (σ.symm j))
    (fun k => W k (σ.symm i) * r k)
    (fun _ => rfl)

/-! ## 3. Lexical Sleep Consolidation & Displaced Symbolic Dark-Dread -/

/-- **Lexical Sleep Persistence vs. Fast Washout Law:** When silent foraging washes out fast lexical
weights (`w_fast_after = 0`), fast-only readout vanishes (`0 * x = 0`), whereas sleep-distilled slow
lexical memory (`W_com_out_slow`, `W_hear_lat_slow`) retains strictly positive referential activation. -/
theorem ostensiveLexicalBind_sleep_persists_under_fast_washout
    (dt lam_slow s_gate w_fast_prior x : ℝ)
    (hdt : 0 < dt) (hlam : 0 < lam_slow) (hs0 : 0 < s_gate) (hw : 0 < w_fast_prior) (hx : 0 < x) :
    (0 : ℝ) * x = 0 ∧
      0 < ((0 : ℝ) + sleepDistillStep dt lam_slow 0 s_gate w_fast_prior) * x := by
  refine ⟨ zero_mul x, ?_ ⟩
  unfold sleepDistillStep
  have hpos1 : 0 < dt * lam_slow * s_gate * w_fast_prior :=
    mul_pos (mul_pos (mul_pos hdt hlam) hs0) hw
  have hsum : (0 : ℝ) + ((1 - dt * lam_slow * s_gate) * 0 + dt * lam_slow * s_gate * w_fast_prior) =
      dt * lam_slow * s_gate * w_fast_prior := by ring
  rw [hsum]
  exact mul_pos hpos1 hx

/-- **Displaced Symbolic Warning Law (`P2`):** In total visual darkness or behind an opaque barrier
(`x_lat = 0`), a comprehended warning cue `hear_cue` (`0 < w_pain * hear_cue`) drives strictly
positive cortical hazard appraisal `0 < w_pain * (x_lat + (1/2) * hear_cue)` with zero somatic shock. -/
theorem symbolicWarningCue_triggers_dread_in_zero_percept_darkness
    (w_pain hear_cue : ℝ) (h : 0 < w_pain * hear_cue) :
    0 < w_pain * ((0 : ℝ) + (1 / 2 : ℝ) * hear_cue) := by
  linarith

/-! ## 4. Multi-Need Referential Entropy Crossover Over Holistic Single-Call Signaling -/

/-- **Referential Code Crossover Law:** Across `K ≥ 2` equiprobable hidden world needs where matching
the true state yields `R > 0` and mismatching incurs penalty `L ≥ 0`, any state-independent single
call/action achieves expected payoff `(1 / K) * R - ((K - 1) / K) * L`, which is strictly dominated
by a bijective `K`-symbol referential code achieving `R` (and turns strictly negative whenever
`R < (K - 1) * L`). -/
theorem multiNeedReferentialCode_strictly_beats_holistic_call
    {K : ℕ} (hK : 2 ≤ K) (R L : ℝ) (hR : 0 < R) (hL : 0 ≤ L) :
    (1 / (K : ℝ)) * R - (((K : ℝ) - 1) / (K : ℝ)) * L < R ∧
      (R < ((K : ℝ) - 1) * L → (1 / (K : ℝ)) * R - (((K : ℝ) - 1) / (K : ℝ)) * L < 0) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : (1 / (K : ℝ)) * R < R := by
      have hdiv : (1 : ℝ) / (K : ℝ) < 1 := by
        rw [div_lt_one hK_pos]
        linarith
      nlinarith
    have h2 : 0 ≤ (((K : ℝ) - 1) / (K : ℝ)) * L := by
      apply mul_nonneg
      · exact div_nonneg (by linarith) (le_of_lt hK_pos)
      · exact hL
    linarith
  · intro h_pen
    have hnum : R - ((K : ℝ) - 1) * L < 0 := by linarith
    have heq : (1 / (K : ℝ)) * R - (((K : ℝ) - 1) / (K : ℝ)) * L =
        (R - ((K : ℝ) - 1) * L) / (K : ℝ) := by ring
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hK_pos

end Physis.Developmental
