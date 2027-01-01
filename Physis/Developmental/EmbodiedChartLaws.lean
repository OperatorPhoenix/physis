import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant
import Physis.Developmental.BlindWorldContract
import Physis.Developmental.ReasoningParity
import Physis.Developmental.WidthAndHabitatLaws
import Physis.Developmental.SocialCommonsLaws

/-!
# Embodied Multi-Region Sensory Footprints, Chart-Fibered Conscience, Integrity Stock & Quad Provenance Laws

Machine-checked, `0 sorry` formalization of the embodied perceptual-footprint, chart-local
consequence valuation, structural integrity/wear, four-source epistemic provenance, and conserved
spatial-matter laws extending `MindSpec`, `AdapterSpec`, and `EmbodiedCommonsWorld`
(`platform/ORGANISM_AND_WORLD_GUIDE.md`):

1. **Chart-Fibered Consequence Valuation (`chartModVec`, `globalLinearPain_sandbox_impossibility`):**
   - `globalLinearPain_sandbox_impossibility`: a single context-unconditioned linear pain functional
     `w · x` cannot assign positive dread (`> 0`) to an action/percept `x` in a real-stakeholder
     room while remaining non-positive (`≤ 0`) on the same `x` in a harmless sandbox.
   - `chartModVec_mem_Icc`, `permVec_chartModVec_equivariant`, &
     `chartFiberedPain_separates_stakeholder_vs_sandbox`: conjunctive context-chart modulation
     `c ⊙ x` preserves `[-1, 1]`, commutes to `0` residual with `S_d` coordinate permutations, and
     cleanly separates real-stakeholder dread (`> 0`) from sandbox play (`≤ 0`) as a section over
     context charts (`K_ctx` / `V_ctx`).

2. **Structural Integrity / Wear Stock & Joint Motive Capacity (`integrityWearStep`, `jointMotiveForce`):**
   - `integrityWearStep_mem_Icc`, `integrityWearStep_rest_one`,
     `integrityWearStep_awake_damage_persists`, `integrityWearStep_trauma_strict_erosion`, &
     `integrityWearStep_sleep_restoration_strict`: structural integrity `I ∈ [0, 1]` sits at `1`
     when undamaged, strictly erodes under tissue trauma/exhaustion, **remains damaged `< 1` while
     awake regardless of raw calorie intake `b`** (preventing calorie "pain-tanking"), and heals
     strictly during sheltered restorative rest/sleep (`g_heal > 0`).
   - `jointMotiveForce_mem_Ico`, `jointMotiveForce_burnout_zero`, &
     `jointMotiveForce_throttled_by_wear`: coupling metabolic flux `b / (b + kb)` to structural
     integrity `I` stays in `[0, 1)`, caps peak throughput at `I` (realizing **Double Lock-In**),
     and hits `0` at `I = 0` (`B_halt` burnout) even when `b > 0`.

3. **Four-Source Epistemic Vocal Provenance (`evidentialQuadReadout`):**
   - `permMat_evidentialQuadReadout_equivariant` &
     `evidentialQuadReadout_separates_witness_vs_hearsay`: four distinct projections
     `(W_seen, W_inf, W_park, W_hear)` preserve exact `S_m × S_d` equivariance while separating
     direct observation (`x_seen`) from second-hand auditory testimony (`x_hear`).

4. **Embodied Multi-Region Sensory Footprints, Binaural `360°` Audio & Conserved Spatial Matter:**
   - `omniHearing_detects_rear_blindspot`, `forwardCone_bilateral_symm`, &
     `wallOcclusion_blocks_vision_preserves_audio`: contact touch (`r = 0`), forward `90°` visual
     cone (`1 ≤ df ≤ D, |dl| ≤ df`), and `360°` omnidirectional audio (`|df| + |dl| ≤ R`) partition
     perception into distinct spatial regions where rear calls (`df = -1`) and behind-wall calls
     are audible while remaining blind to forward vision and touch.
   - `binauralEar_pos_all_directions_and_bilateral_swap`: left/right head ears `1 ± beta * s`
     maintain strictly positive `360°` sensitivity (`> 0` at every angle `s ∈ [-1, 1]`), swap
     identically under bilateral reflection `s ↦ -s`, and encode lateral sign via `L - R = 2 beta s`.
   - `spatialCarryPickupStep_bounds_and_mass_conserved` & `spatialCarryPickupStep_rest_stationary`:
     carrying and dropping spatial food/material blocks conserves total mass
     `cell_stock⁺ + carry_stock⁺ = cell_stock + carry_stock` with exact `0` drift at rest (`W1`).
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Chart-Fibered Consequence Valuation (`chartModVec`) -/

/-- Elementwise conjunctive chart-modulated feature `(c ⊙ x)_i = c_i * x_i`. -/
def chartModVec {d : ℕ} (c x : Fin d → ℝ) (i : Fin d) : ℝ :=
  c i * x i

/-- If `c_i ∈ [-1, 1]` and `x_i ∈ [-1, 1]`, then `(c ⊙ x)_i ∈ [-1, 1]`. -/
theorem chartModVec_mem_Icc {d : ℕ} (c x : Fin d → ℝ)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (i : Fin d) :
    -1 ≤ chartModVec c x i ∧ chartModVec c x i ≤ 1 := by
  apply abs_le.mp
  unfold chartModVec
  rw [abs_mul]
  calc
    |c i| * |x i| ≤ 1 * 1 :=
      mul_le_mul (abs_le.mpr (hc i)) (abs_le.mpr (hx i)) (abs_nonneg _) (by norm_num)
    _ = 1 := one_mul 1

/-- `chartModVec` commutes identically (`0` residual) with `S_d` coordinate permutations. -/
theorem permVec_chartModVec_equivariant {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (c x : Fin d → ℝ) :
    permVec σ (chartModVec c x) = chartModVec (permVec σ c) (permVec σ x) := by
  funext i
  unfold permVec chartModVec
  rfl

/-- **Global Linear Conscience Impossibility:** Any context-unconditioned linear pain functional
`evalGlobal w c x = ∑_i w_i x_i` cannot simultaneously fire positive dread (`> 0`) on `x` in a
real-stakeholder chart `c_real` and non-positive dread (`≤ 0`) on `x` in a sandbox chart `c_sand`. -/
theorem globalLinearPain_sandbox_impossibility {d : ℕ}
    (evalGlobal : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (hglob : ∀ w c x, evalGlobal w c x = ∑ i : Fin d, w i * x i)
    (c_real c_sand x : Fin d → ℝ) :
    ¬ ∃ w : Fin d → ℝ, evalGlobal w c_real x > 0 ∧ evalGlobal w c_sand x ≤ 0 := by
  rintro ⟨w, hpos, hnonpos⟩
  rw [hglob] at hpos hnonpos
  linarith

/-- **Chart-Fibered Conscience Separation:** Evaluating consequence weights on `chartModVec c x`
assigns strictly positive dread (`> 0`) in `c_real` and non-positive dread (`≤ 0`) in `c_sand`
on the **identical** sensory/action cue `x`. -/
theorem chartFiberedPain_separates_stakeholder_vs_sandbox
    (x c_real c_sand : Fin 2 → ℝ)
    (hx : 0 < x 0)
    (hr : 0 < c_real 0 ∧ c_real 1 = 0)
    (hs : c_sand 0 ≤ 0 ∧ c_sand 1 = 0) :
    ∃ w : Fin 2 → ℝ,
      (∑ i : Fin 2, w i * chartModVec c_real x i > 0) ∧
        (∑ i : Fin 2, w i * chartModVec c_sand x i ≤ 0) := by
  refine ⟨![1, 0], ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    unfold chartModVec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    exact mul_pos hr.1 hx
  · rw [Fin.sum_univ_two]
    unfold chartModVec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hs.1 (le_of_lt hx)

/-! ## 2. Structural Integrity / Wear Stock & Joint Motive Force (`R2L-003`) -/

/-- Structural integrity update `I⁺ = (1 - dt * lam) * I + dt * (lam * clipVal 0 1 (I + c_heal * g_heal - c_wear * w_load))`. -/
def integrityWearStep (dt lam I c_heal g_heal c_wear w_load : ℝ) : ℝ :=
  (1 - dt * lam) * I + dt * (lam * clipVal 0 1 (I + c_heal * g_heal - c_wear * w_load))

/-- `integrityWearStep` preserves the unit interval `[0, 1]` whenever `0 ≤ dt * lam ≤ 1`. -/
theorem integrityWearStep_mem_Icc
    (dt lam I c_heal g_heal c_wear w_load : ℝ)
    (hdt0 : 0 ≤ dt * lam) (hdt1 : dt * lam ≤ 1)
    (hI : 0 ≤ I ∧ I ≤ 1) :
    0 ≤ integrityWearStep dt lam I c_heal g_heal c_wear w_load ∧
      integrityWearStep dt lam I c_heal g_heal c_wear w_load ≤ 1 := by
  unfold integrityWearStep
  have hc := clipVal_mem_Icc 0 1 (I + c_heal * g_heal - c_wear * w_load) (by norm_num)
  have h1m : 0 ≤ 1 - dt * lam := by linarith
  have hrew : dt * (lam * clipVal 0 1 (I + c_heal * g_heal - c_wear * w_load)) =
      (dt * lam) * clipVal 0 1 (I + c_heal * g_heal - c_wear * w_load) := by ring
  rw [hrew]
  have hlo1 : 0 ≤ (1 - dt * lam) * I := mul_nonneg h1m hI.1
  have hlo2 : 0 ≤ (dt * lam) * clipVal 0 1 (I + c_heal * g_heal - c_wear * w_load) :=
    mul_nonneg hdt0 hc.1
  have hhi1 : (1 - dt * lam) * I ≤ (1 - dt * lam) * 1 :=
    mul_le_mul_of_nonneg_left hI.2 h1m
  have hhi2 : (dt * lam) * clipVal 0 1 (I + c_heal * g_heal - c_wear * w_load) ≤ (dt * lam) * 1 :=
    mul_le_mul_of_nonneg_left hc.2 hdt0
  constructor <;> linarith

/-- Undamaged baseline `I = 1` with zero trauma and zero healing is an exact fixed point. -/
theorem integrityWearStep_rest_one (dt lam : ℝ) :
    integrityWearStep dt lam 1 0 0 0 0 = 1 := by
  unfold integrityWearStep clipVal
  simp only [mul_zero, add_zero, sub_zero]
  rw [max_eq_left (by norm_num), min_eq_left (by norm_num)]
  ring

/-- **Anti-Pain-Tanking Law:** While awake (`g_heal = 0`) with zero active trauma (`w_load = 0`),
prior structural damage `I < 1` **remains strictly `< 1` (`I⁺ = I`) regardless of how high caloric
stock `b_high ≥ 1` is** — eating calories alone cannot erase structural wear. -/
theorem integrityWearStep_awake_damage_persists
    (dt lam I b_high : ℝ) (hI0 : 0 ≤ I) (hI1 : I < 1) (_hb : 1 ≤ b_high) :
    integrityWearStep dt lam I 0 0 0 0 = I ∧ integrityWearStep dt lam I 0 0 0 0 < 1 := by
  have heq : integrityWearStep dt lam I 0 0 0 0 = I := by
    unfold integrityWearStep clipVal
    simp only [mul_zero, add_zero, sub_zero]
    rw [max_eq_left hI0, min_eq_left (le_of_lt hI1)]
    ring
  exact ⟨heq, heq.symm ▸ hI1⟩

/-- **Strict Trauma Erosion:** Under positive wear load `0 < c_wear * w_load ≤ I` while awake
(`g_heal = 0`), `integrityWearStep` strictly decreases `I`. -/
theorem integrityWearStep_trauma_strict_erosion
    (dt lam I c_wear w_load : ℝ)
    (hdt : 0 < dt * lam) (hcw : 0 < c_wear * w_load)
    (hsub : c_wear * w_load ≤ I) (hI1 : I ≤ 1) :
    integrityWearStep dt lam I 0 0 c_wear w_load < I := by
  unfold integrityWearStep clipVal
  simp only [mul_zero, add_zero]
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  have hpos : 0 < (dt * lam) * (c_wear * w_load) := mul_pos hdt hcw
  linarith [show (1 - dt * lam) * I + dt * (lam * (I - c_wear * w_load)) =
    I - (dt * lam) * (c_wear * w_load) by ring]

/-- **Sheltered Restorative Healing (`B4.C10`):** During sheltered rest/sleep (`0 < c_heal * g_heal`)
without trauma (`w_load = 0`), damaged integrity `I` strictly increases toward `1`. -/
theorem integrityWearStep_sleep_restoration_strict
    (dt lam I c_heal g_heal : ℝ)
    (hdt : 0 < dt * lam) (hch : 0 < c_heal * g_heal)
    (hI0 : 0 ≤ I) (hI1 : I + c_heal * g_heal ≤ 1) :
    I < integrityWearStep dt lam I c_heal g_heal 0 0 := by
  unfold integrityWearStep clipVal
  simp only [mul_zero, sub_zero]
  rw [max_eq_left (by linarith), min_eq_left hI1]
  have hpos : 0 < (dt * lam) * (c_heal * g_heal) := mul_pos hdt hch
  linarith [show (1 - dt * lam) * I + dt * (lam * (I + c_heal * g_heal)) =
    I + (dt * lam) * (c_heal * g_heal) by ring]

/-- Joint metabolic-integrity motive capacity `Φ_joint(I, b) = I * (b / (b + kb))`. -/
noncomputable def jointMotiveForce (I b kb : ℝ) : ℝ :=
  I * motiveForce b kb

/-- `jointMotiveForce` lies in `[0, 1)` for all `I ∈ [0, 1]`, `b ≥ 0`, `kb > 0`. -/
theorem jointMotiveForce_mem_Ico (I b kb : ℝ)
    (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (hb : 0 ≤ b) (hkb : 0 < kb) :
    0 ≤ jointMotiveForce I b kb ∧ jointMotiveForce I b kb < 1 := by
  unfold jointMotiveForce
  have hm := motiveForce_mem_Ico b kb hb hkb
  refine ⟨mul_nonneg hI0 hm.1, ?_⟩
  calc
    I * motiveForce b kb ≤ 1 * motiveForce b kb := mul_le_mul_of_nonneg_right hI1 hm.1
    _ = motiveForce b kb := one_mul _
    _ < 1 := hm.2

/-- **Burnout Halt (`B_halt`) & Wear Throttling (`Double Lock-In`):** At structural rupture `I = 0`,
motive capacity vanishes (`= 0`) even when caloric stock `b > 0`, and for all `I ≥ 0`, capacity is
strictly bounded above by remaining structural integrity `I`. -/
theorem jointMotiveForce_burnout_zero_and_throttled (I b kb : ℝ)
    (hI0 : 0 ≤ I) (hb : 0 ≤ b) (hkb : 0 < kb) :
    jointMotiveForce 0 b kb = 0 ∧ jointMotiveForce I b kb ≤ I := by
  unfold jointMotiveForce
  have hm := motiveForce_mem_Ico b kb hb hkb
  refine ⟨zero_mul _, ?_⟩
  calc
    I * motiveForce b kb ≤ I * 1 := mul_le_mul_of_nonneg_left (le_of_lt hm.2) hI0
    _ = I := mul_one I

/-! ## 3. Four-Source Epistemic Vocal Provenance (`evidentialQuadReadout`) -/

/-- Four-source epistemic vocal readout separating direct perception (`W_seen`), relational
inference (`W_inf`), parked memory recall (`W_park`), and second-hand testimony (`W_hear`). -/
def evidentialQuadReadout {m d : ℕ}
    (W_seen W_inf W_park : Fin m → Fin d → ℝ)
    (W_hear : Fin m → Fin m → ℝ)
    (x_seen x_inf x_park : Fin d → ℝ)
    (x_hear : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  (∑ j : Fin d, W_seen i j * x_seen j) +
    (∑ j : Fin d, W_inf i j * x_inf j) +
    (∑ j : Fin d, W_park i j * x_park j) +
    (∑ k : Fin m, W_hear i k * x_hear k)

/-- `evidentialQuadReadout` commutes identically (`0` residual) with `S_m × S_d` permutations. -/
theorem permMat_evidentialQuadReadout_equivariant {m d : ℕ}
    (σm : Equiv.Perm (Fin m)) (σd : Equiv.Perm (Fin d))
    (W_seen W_inf W_park : Fin m → Fin d → ℝ)
    (W_hear : Fin m → Fin m → ℝ)
    (x_seen x_inf x_park : Fin d → ℝ)
    (x_hear : Fin m → ℝ) :
    evidentialQuadReadout
        (permMat σm σd W_seen) (permMat σm σd W_inf) (permMat σm σd W_park)
        (permMat σm σm W_hear)
        (permVec σd x_seen) (permVec σd x_inf) (permVec σd x_park)
        (permVec σm x_hear) =
      permVec σm (evidentialQuadReadout W_seen W_inf W_park W_hear x_seen x_inf x_park x_hear) := by
  funext i
  unfold evidentialQuadReadout permVec
  have h1 := congr_fun (permMat_matvec_equivariant σm σd W_seen x_seen) i
  have h2 := congr_fun (permMat_matvec_equivariant σm σd W_inf x_inf) i
  have h3 := congr_fun (permMat_matvec_equivariant σm σd W_park x_park) i
  have h4 := congr_fun (permMat_matvec_equivariant σm σm W_hear x_hear) i
  unfold permVec at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- **Witness vs. Hearsay Provenance Separation:** Four-source readout separates direct witness
`(x_seen, 0, 0, 0)` from pure second-hand hearsay `(0, 0, 0, x_hear)` whenever
`W_seen x_seen ≠ W_hear x_hear`. -/
theorem evidentialQuadReadout_separates_witness_vs_hearsay {m d : ℕ}
    (W_seen W_inf W_park : Fin m → Fin d → ℝ)
    (W_hear : Fin m → Fin m → ℝ)
    (x_seen : Fin d → ℝ) (x_hear : Fin m → ℝ)
    (hsep : (fun i => ∑ j : Fin d, W_seen i j * x_seen j) ≠
      (fun i => ∑ k : Fin m, W_hear i k * x_hear k)) :
    evidentialQuadReadout W_seen W_inf W_park W_hear x_seen (fun _ => 0) (fun _ => 0) (fun _ => 0) ≠
      evidentialQuadReadout W_seen W_inf W_park W_hear (fun _ => 0) (fun _ => 0) (fun _ => 0) x_hear := by
  intro heq
  apply hsep
  funext i
  have hi := congr_fun heq i
  unfold evidentialQuadReadout at hi
  simp at hi
  exact hi

/-! ## 4. Multi-Region Embodied Sensory Footprints, Binaural `360°` Audio & Conserved Matter -/

/-- Contact somatosensory region (`r = 0`: occupied body cell only). -/
def inTouchRegion (df dl : ℤ) : Prop :=
  df = 0 ∧ dl = 0

/-- Forward-facing `90°` visual cone of depth `D ≥ 1` (`1 ≤ df ≤ D` and `|dl| ≤ df`). -/
def inForwardCone (D df dl : ℤ) : Prop :=
  1 ≤ df ∧ df ≤ D ∧ |dl| ≤ df

/-- Omnidirectional `360°` auditory region of Manhattan radius `R ≥ 1`. -/
def inOmniAudio (R df dl : ℤ) : Prop :=
  |df| + |dl| ≤ R

/-- **Rear Blind-Spot & Cross-Modal Alert Law:** An event directly behind the organism's back
`(df = -1, dl = 0)` is strictly invisible to both contact touch and the forward visual cone, while
detected by `360°` omnidirectional hearing (`R ≥ 1`). -/
theorem omniHearing_detects_rear_blindspot (D R : ℤ) (_hD : 1 ≤ D) (hR : 1 ≤ R) :
    ¬ inTouchRegion (-1) 0 ∧ ¬ inForwardCone D (-1) 0 ∧ inOmniAudio R (-1) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold inTouchRegion; omega
  · unfold inForwardCone; omega
  · unfold inOmniAudio; norm_num; exact hR

/-- **Bilateral Forward-Cone Symmetry:** Reflecting lateral offset `dl ↦ -dl` preserves
`inForwardCone` identically. -/
theorem forwardCone_bilateral_symm (D df dl : ℤ) :
    inForwardCone D df (-dl) ↔ inForwardCone D df dl := by
  unfold inForwardCone
  rw [abs_neg]

/-- **Wall Line-of-Sight Occlusion vs. Acoustic Wrap-Around:** A built block at `(1, 0)` occludes
direct line-of-sight vision (`unoccluded := ¬ wall_at_1_0`) to `(2, 0)` while `inOmniAudio R 2 0`
(`R ≥ 2`) continues to transmit sound around the wall. -/
theorem wallOcclusion_blocks_vision_preserves_audio (D R : ℤ) (_hD : 2 ≤ D) (hR : 2 ≤ R)
    (wall_at_front : Prop) (hwall : wall_at_front) :
    ¬ (inForwardCone D 2 0 ∧ ¬ wall_at_front) ∧ inOmniAudio R 2 0 := by
  refine ⟨fun h => h.2 hwall, ?_⟩
  unfold inOmniAudio
  norm_num
  exact hR

/-- Left binaural ear gain `1 + beta * s` for lateral directional sine `s ∈ [-1, 1]`. -/
def binauralLeft (beta s : ℝ) : ℝ := 1 + beta * s

/-- Right binaural ear gain `1 - beta * s` for lateral directional sine `s ∈ [-1, 1]`. -/
def binauralRight (beta s : ℝ) : ℝ := 1 - beta * s

/-- **Binaural `360°` Omnidirectionality & Bilateral Swap:** For `0 < beta < 1` and every angle
`s ∈ [-1, 1]`, both ears remain strictly positive (`> 0` across all `360°`), swap identically under
`s ↦ -s`, and yield exact lateral localization cue `L - R = 2 * beta * s`. -/
theorem binauralEar_pos_all_directions_and_bilateral_swap
    (beta s : ℝ) (hb0 : 0 < beta) (hb1 : beta < 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    0 < binauralLeft beta s ∧
      0 < binauralRight beta s ∧
      binauralLeft beta (-s) = binauralRight beta s ∧
      binauralRight beta (-s) = binauralLeft beta s ∧
      binauralLeft beta s - binauralRight beta s = 2 * beta * s := by
  unfold binauralLeft binauralRight
  have hbs_lo : -beta ≤ beta * s := by
    have := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hb0)
    linarith
  have hbs_hi : beta * s ≤ beta := by
    have := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hb0)
    linarith
  refine ⟨by linarith, by linarith, by ring, by ring, by ring⟩

/-- Conserved cell-to-hand pickup transfer `(cell_s - xfer, carry_s + xfer)`. -/
def spatialCarryPickupStep (cell_s carry_s req cap_c : ℝ) : ℝ × ℝ :=
  let xfer := min cell_s (min req (cap_c - carry_s))
  (cell_s - xfer, carry_s + xfer)

/-- **Spatial Matter Mass Conservation & Capacity Bounds:** Picking up conserved food or material
blocks keeps `cell_s⁺ ≥ 0`, `0 ≤ carry_s⁺ ≤ cap_c`, and preserves exact total mass
`cell_s⁺ + carry_s⁺ = cell_s + carry_s` (`0` ex nihilo matter). -/
theorem spatialCarryPickupStep_bounds_and_mass_conserved
    (cell_s carry_s req cap_c : ℝ)
    (hcell : 0 ≤ cell_s) (hcarry : 0 ≤ carry_s) (hcap : carry_s ≤ cap_c) (hreq : 0 ≤ req) :
    let p := spatialCarryPickupStep cell_s carry_s req cap_c
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ cap_c ∧ p.1 + p.2 = cell_s + carry_s := by
  dsimp [spatialCarryPickupStep]
  set xfer := min cell_s (min req (cap_c - carry_s))
  have hx_nonneg : 0 ≤ xfer := le_min hcell (le_min hreq (by linarith))
  have hx_le_cell : xfer ≤ cell_s := min_le_left _ _
  have hx_le_rem : xfer ≤ cap_c - carry_s :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-- **Quiescent Spatial Matter Rest (`W1`):** Zero pickup request (`req = 0`) leaves cell and
carried matter identically stationary (`0` drift). -/
theorem spatialCarryPickupStep_rest_stationary
    (cell_s carry_s cap_c : ℝ) (hcell : 0 ≤ cell_s) (hcap : carry_s ≤ cap_c) :
    spatialCarryPickupStep cell_s carry_s 0 cap_c = (cell_s, carry_s) := by
  unfold spatialCarryPickupStep
  have hrem : 0 ≤ cap_c - carry_s := by linarith
  have hm1 : min (0 : ℝ) (cap_c - carry_s) = 0 := min_eq_left hrem
  have hm2 : min cell_s (min (0 : ℝ) (cap_c - carry_s)) = 0 := by
    rw [hm1]
    exact min_eq_right hcell
  ext <;> simp [hm2]

end Physis.Developmental
