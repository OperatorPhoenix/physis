import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.EmbodiedChartLaws

/-!
# Paleolithic-to-Neolithic Crucible Physics, Biosonar, Trophallaxis, Zoopharmacognosy, Pack-vs-Phalanx & Stigmergic Stone Glyphs

Machine-checked, `0 sorry` formalization of the seven physical field couplings and the fixed-capacity
`0`-ULP OpenMP Arena pool-sum identity governing `CrucibleWorld`, `FixedSlotArena`, and
`platform/ORGANISM_AND_WORLD_GUIDE.md`:

1. **Pitch-Black Underdark Illumination & Hearth Bioavailability (`illuminationVisibility_dark_blind_and_hearth_lit`,
   `hearthCooking_strict_bioavailability_and_fuel_rest_zero`):**
   - In unlit caverns (`light = 0`) with no active hearth (`hearth = 0`), visual gating
     `clipVal 0 1 (light + hearth) * x = 0` enforces complete visual blindness, whereas igniting a
     nearby hearth (`hearth > 0`) restores strictly positive visibility (`> 0`).
   - Thermal cooking near an active hearth (`lit > 0`, `alpha_cook > 0`) strictly amplifies bioavailable
     caloric yield `(1 + alpha_cook * lit) * raw_food > raw_food`, while hearth fuel decay preserves
     non-negativity and exact `0` rest drift (`W1`) when unlit (`fuel = 0, ignite = 0`).

2. **Active Biosonar Reflection & Wall-Muffled Whisper-vs-Shout Acoustics
   (`biosonarEcho_rest_zero_and_bilateral_swap`, `wallMuffledAcoustic_whisper_local_shout_global`):**
   - Active vocal obstacle reflection (`voc_amp * refl`) vanishes identically at rest (`voc_amp = 0`,
     preserving `W1` quiescent stationarity), turns strictly positive near cave walls when clicking
     (`voc_amp > 0, refl_L > 0`), and swaps `(echo_L, echo_R)` identically under bilateral reflection.
   - Intervening stone walls attenuate acoustic amplitude strictly (`0 < muffle < 1`), while inverse-square
     spread `1 + d_far^2` separates short-range room whispers (`≤ th` at `d_far`) from long-range
     sentinel alarm shouts (`> th` at `d_far`).

3. **Neolithic Enclosed Agriculture vs. Open-Plain Grazing (`neolithicCropEnclosure_beats_open_grazing`):**
   - Planting conserved seed mass `c_seed > 0` for delayed harvest `Y > c_seed` suffers strictly
     negative net return `(1 - loss_open) * Y - c_seed < 0` in open plains when roaming grazer
     depredation `loss_open > 1 - c_seed / Y`, whereas enclosing fertile loam inside `EDC_ont` stone
     walls (`loss_walled = 0`) yields strictly positive net agricultural surplus `Y - c_seed > 0`.

4. **Direct Trophallaxis / Nursing & Grandmother Altricial Crossover
   (`trophallaxisNursing_bounds_and_conserved`, `grandmotherAlloparenting_altricial_crossover`):**
   - Direct elder-to-juvenile caloric nursing `0 ≤ delta_n ≤ b_elder` preserves `[0, 4]` metabolic
     bounds, conserves total metabolic stock `(b_elder - delta_n) + (b_infant + delta_n) = b_elder + b_infant`
     (`0` ground loss), and lifts vulnerable neonates (`1/8 ≤ b_infant + delta_n`) to exact `0`
     starvation-wear load (`reluVal (1/8 - b_next) = 0`).
   - When an altricial `32x8` big-brained infant's solo foraging falls below its cortical basal burn
     (`(3/4) * y_inf < Phi * c_big`), solo net drift is strictly negative (`< 0`), whereas elder
     alloparenting flow `n_flow` exceeding the deficit flips neonatal growth strictly positive (`> 0`).

5. **Zoopharmacognosy & Toxin Wear Asymmetry (`zoopharmacognosy_herb_heals_toxin_erodes`):**
   - Consuming medicinal flora (`h_med > 0`) strictly accelerates structural integrity restoration
     `integrityWearStep` above baseline sleep (`g_heal = s_gate`), whereas ingesting aposematic
     nightshade (`loss_tox > 0`) strictly erodes awake `I_int < 1`.

6. **Wolf-Pack Flanking vs. Herd/Parapet Phalanx Geometry (`packFlank_vs_herdPhalanx_conserved_trauma`):**
   - Braced herd/parapet phalanx attenuation (`0 < phalanx_atten < 1`) strictly reduces somatic strike
     trauma below baseline (`base_dmg * phalanx_atten < base_dmg`), coordinated pack flanking
     (`1 < flank_mult`) strictly amplifies trauma (`base_dmg < base_dmg * flank_mult`), and trophic
     routing `η * dmg + (1 - η) * dmg = dmg` conserves ecosystem biomass at every multiplier.

7. **Stigmergic Cave-Wall Stone Glyphs & Fixed-Slot Arena Sum Identity
   (`stoneGlyphInscribeStep_mem_Icc_and_rest_stationary`, `permVec_stoneGlyphInscribe_equivariant`,
   `arenaMaskedPoolSum_eq_exact_subset`):**
   - Carving pigment/glyph marks `stoneGlyphInscribeStep g sig w = (1 - w) * g + w * clipVal (-1) 1 sig`
     preserves `[-1, 1]`, holds `g` **identically stationary when `w = 0`** (`W1` rest stationarity +
     trans-generational permanence after the author dies), and commutes identically (`0` residual) with
     arbitrary `S_C` glyph-channel permutations (`W4` ontology blindness).
   - Summing over a pre-allocated fixed capacity `0 .. cap - 1` with active-instance indicator
     `k < n_pool` (`n_pool ≤ cap`) equals the exact `Finset.range n_pool` family sum (`0`-ULP Arena
     equivalence).
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Pitch-Black Cavern Illumination & Hearth Cooking Bioavailability -/

/-- Local illumination factor `clipVal 0 1 (light + hearth)` gating non-luminous visual perception. -/
noncomputable def illuminationGate (light hearth : ℝ) : ℝ :=
  clipVal 0 1 (light + hearth)

/-- **Cavern Blindness & Hearth Illumination Law:** In an unlit cavern (`light = 0`) with no hearth
(`hearth = 0`), non-luminous visual features vanish identically (`0`), whereas an active hearth
(`hearth > 0`) restores strictly positive visibility (`> 0`). -/
theorem illuminationVisibility_dark_blind_and_hearth_lit
    (hearth x : ℝ) (hx : 0 < x) (hh : 0 < hearth) :
    illuminationGate 0 0 * x = 0 ∧ 0 < illuminationGate 0 hearth * x := by
  unfold illuminationGate clipVal
  refine ⟨?_, ?_⟩
  · norm_num
  · have hpos : 0 < min (max ((0 : ℝ) + hearth) 0) 1 := by
      have hmx : 0 < max ((0 : ℝ) + hearth) 0 := lt_max_of_lt_left (by linarith)
      exact lt_min hmx (by norm_num)
    exact mul_pos hpos hx

/-- **Hearth Cooking Bioavailability & Quiescent Fuel Conservation:** Active hearth heat (`lit > 0`,
`alpha_cook > 0`) strictly increases bioavailable yield above raw food, while fuel burn preserves
non-negativity (`dt * burn ≤ 1`) and exact `0` drift at rest (`fuel = 0, ignite = 0`). -/
theorem hearthCooking_strict_bioavailability_and_fuel_rest_zero
    (raw_food alpha_cook lit dt burn fuel : ℝ)
    (hfood : 0 < raw_food) (hcook : 0 < alpha_cook) (hlit : 0 < lit)
    (_hdt : 0 ≤ dt) (_hburn : 0 ≤ burn) (hdtburn : dt * burn ≤ 1) (hfuel : 0 ≤ fuel) :
    raw_food < (1 + alpha_cook * lit) * raw_food ∧
      0 ≤ (1 - dt * burn) * fuel ∧
      (1 - dt * burn) * 0 + 0 = 0 := by
  have hprod : 0 < alpha_cook * lit := mul_pos hcook hlit
  refine ⟨?_, mul_nonneg (by linarith) hfuel, by ring⟩
  nlinarith

/-! ## 2. Active Biosonar Obstacle Reflection & Whisper-vs-Shout Acoustics -/

/-- **Active Biosonar Quiescence & Bilateral Ear Swap:** Obstacle echo `voc_amp * refl` is `0` when
silent (`voc_amp = 0`), strictly positive when clicking near a wall (`voc_amp > 0, refl_L > 0`), and
swaps Left/Right channels identically under bilateral reflection. -/
theorem biosonarEcho_rest_zero_and_bilateral_swap
    (voc_amp refl_L refl_R : ℝ) (hvoc : 0 < voc_amp) (hL : 0 < refl_L) :
    (0 : ℝ) * refl_L = 0 ∧
      0 < voc_amp * refl_L ∧
      (voc_amp * refl_R, voc_amp * refl_L) = Prod.swap (voc_amp * refl_L, voc_amp * refl_R) := by
  exact ⟨by ring, mul_pos hvoc hL, rfl⟩

/-- **Wall-Muffled Whisper vs. Sentinel Shout Law:** Stone-wall muffling (`0 < muffle < 1`) strictly
attenuates distant calls, while amplitude scaling separates short-range whispers (`≤ th` at `d_far`)
from long-range alarms (`> th` at `d_far`). -/
theorem wallMuffledAcoustic_whisper_local_shout_global
    (muffle amp_w amp_s d_far th : ℝ)
    (_hm0 : 0 < muffle) (hm1 : muffle < 1) (_hdfar : 0 ≤ d_far) (hth : 0 < th)
    (hw : amp_w ≤ th * (1 + d_far ^ 2)) (hs : th * (1 + d_far ^ 2) < amp_s) :
    muffle * (amp_s / (1 + d_far ^ 2)) < amp_s / (1 + d_far ^ 2) ∧
      amp_w / (1 + d_far ^ 2) ≤ th ∧
      th < amp_s / (1 + d_far ^ 2) := by
  have hden : 0 < 1 + d_far ^ 2 := by positivity
  have hamps : 0 < amp_s := lt_trans (mul_pos hth hden) hs
  have hquot_pos : 0 < amp_s / (1 + d_far ^ 2) := div_pos hamps hden
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · exact (div_le_iff₀ hden).mpr hw
  · exact (lt_div_iff₀ hden).mpr hs

/-! ## 3. Neolithic Enclosed Agriculture vs. Open-Field Grazing -/

/-- **Neolithic Enclosure Advantage:** Planting seed `c_seed > 0` for delayed crop yield `Y > c_seed`
loses net energy in open fields when grazer loss `loss_open > 1 - c_seed / Y`, whereas enclosing loam
inside `EDC_ont` stone walls (`loss = 0`) earns strictly positive net surplus `Y - c_seed > 0`. -/
theorem neolithicCropEnclosure_beats_open_grazing
    (Y c_seed loss_open : ℝ)
    (hY : 0 < Y) (_hc : 0 < c_seed) (hsurp : c_seed < Y)
    (hopen : 1 - c_seed / Y < loss_open) :
    (1 - loss_open) * Y - c_seed < 0 ∧ 0 < Y - c_seed := by
  refine ⟨?_, by linarith⟩
  have hmul : (1 - loss_open) * Y < (c_seed / Y) * Y := by
    have h1 : 1 - loss_open < c_seed / Y := by linarith
    exact mul_lt_mul_of_pos_right h1 hY
  have hdiv : (c_seed / Y) * Y = c_seed := div_mul_cancel₀ c_seed (ne_of_gt hY)
  linarith

/-! ## 4. Direct Trophallaxis / Nursing & Grandmother Altricial Crossover -/

/-- **Conserved Trophallaxis & Starvation-Wear Shielding:** Direct caloric nursing `0 ≤ delta_n ≤ b_elder`
keeps stocks inside `[0, 4]`, conserves `b_elder + b_infant`, and zeroes neonatal starvation wear
`reluVal (1/8 - b_next) = 0` once `1/8 ≤ b_infant + delta_n`. -/
theorem trophallaxisNursing_bounds_and_conserved
    (b_elder b_infant delta_n : ℝ)
    (_hd0 : 0 ≤ delta_n) (hde : delta_n ≤ b_elder)
    (hsum : b_infant + delta_n ≤ 4) (hlift : (1 / 8 : ℝ) ≤ b_infant + delta_n) :
    0 ≤ b_elder - delta_n ∧
      b_infant + delta_n ≤ 4 ∧
      (b_elder - delta_n) + (b_infant + delta_n) = b_elder + b_infant ∧
      reluVal ((1 / 8 : ℝ) - (b_infant + delta_n)) = 0 := by
  unfold reluVal
  refine ⟨by linarith, hsum, by ring, max_eq_right (by linarith)⟩

/-- **Grandmother / Alloparenting Altricial Crossover:** A big-brained altricial infant (`c_big`) whose
solo early intake satisfies `(3/4) * y_inf < Phi * c_big` shrinks alone (`< 0`), yet achieves strictly
positive net growth (`> 0`) under elder nursing flow `n_flow`. -/
theorem grandmotherAlloparenting_altricial_crossover
    (y_inf n_flow Phi c_big : ℝ)
    (hsolo : (3 / 4 : ℝ) * y_inf < Phi * c_big)
    (hnurse : Phi * c_big < (3 / 4 : ℝ) * (y_inf + n_flow)) :
    (3 / 4 : ℝ) * y_inf - Phi * c_big < 0 ∧
      0 < (3 / 4 : ℝ) * (y_inf + n_flow) - Phi * c_big := by
  exact ⟨by linarith, by linarith⟩

/-! ## 5. Zoopharmacognosy & Toxin Structural Integrity Asymmetry -/

/-- **Medicinal Herb Restoration vs. Nightshade Toxin Erosion:** Medicinal herb intake (`h_med > 0`)
strictly increases `integrityWearStep` healing above baseline sleep `s_gate`, whereas nightshade toxin
(`loss_tox > 0`) strictly erodes awake structural integrity `I < 1`. -/
theorem zoopharmacognosy_herb_heals_toxin_erodes
    (dt lam I c_heal s_gate h_med c_wear loss_tox : ℝ)
    (hdtlam0 : 0 < dt * lam) (_hdtlam1 : dt * lam ≤ 1)
    (hc_h : 0 < c_heal) (hs : 0 ≤ s_gate) (hh : 0 < h_med)
    (hsum_h : I + c_heal * (s_gate + h_med) ≤ 1)
    (hc_w : 0 < c_wear) (htox : 0 < loss_tox)
    (hI0 : 0 < I) (_hI1 : I < 1) :
    integrityWearStep dt lam I c_heal s_gate c_wear 0 <
      integrityWearStep dt lam I c_heal (s_gate + h_med) c_wear 0 ∧
      integrityWearStep dt lam I c_heal 0 c_wear loss_tox < I := by
  unfold integrityWearStep clipVal
  refine ⟨?_, ?_⟩
  · simp only [mul_zero, sub_zero]
    have h1_lo : 0 ≤ I + c_heal * s_gate := by nlinarith
    have h1_hi : I + c_heal * s_gate ≤ 1 := by nlinarith
    have h2_lo : 0 ≤ I + c_heal * (s_gate + h_med) := by nlinarith
    rw [max_eq_left h1_lo, min_eq_left h1_hi, max_eq_left h2_lo, min_eq_left hsum_h]
    have hdiff : c_heal * s_gate < c_heal * (s_gate + h_med) := by nlinarith
    nlinarith
  · simp only [mul_zero, add_zero]
    have hw_pos : 0 < c_wear * loss_tox := mul_pos hc_w htox
    have hsub_lt : min (max (I - c_wear * loss_tox) 0) 1 < I := by
      have hmax_lt : max (I - c_wear * loss_tox) 0 < I := max_lt (by linarith) hI0
      exact lt_of_le_of_lt (min_le_left _ _) hmax_lt
    have hprod_lt : dt * (lam * min (max (I - c_wear * loss_tox) 0) 1) < (dt * lam) * I := by
      have hrew : dt * (lam * min (max (I - c_wear * loss_tox) 0) 1) =
          (dt * lam) * min (max (I - c_wear * loss_tox) 0) 1 := by ring
      rw [hrew]
      exact mul_lt_mul_of_pos_left hsub_lt hdtlam0
    linarith

/-! ## 6. Wolf-Pack Flanking vs. Herd/Parapet Phalanx Geometry -/

/-- **Pack-Flank Amplification, Phalanx Shielding & Conserved Biomass:** Braced phalanx posture
(`0 < phalanx_atten < 1`) strictly reduces somatic trauma below baseline, pack flanking (`1 < flank_mult`)
strictly amplifies trauma above baseline, and predator+carrion split `η * dmg + (1 - η) * dmg = dmg`
conserves total biomass identically. -/
theorem packFlank_vs_herdPhalanx_conserved_trauma
    (base_dmg flank_mult phalanx_atten eta : ℝ)
    (hb : 0 < base_dmg) (hf : 1 < flank_mult)
    (_hp0 : 0 < phalanx_atten) (hp1 : phalanx_atten < 1)
    (_he0 : 0 ≤ eta) (_he1 : eta ≤ 1) :
    base_dmg * phalanx_atten < base_dmg ∧
      base_dmg < base_dmg * flank_mult ∧
      ∀ dmg : ℝ, eta * dmg + (1 - eta) * dmg = dmg := by
  refine ⟨by nlinarith, by nlinarith, fun dmg => by ring⟩

/-! ## 7. Stigmergic Stone-Glyph Persistence, `S_C` Equivariance & Fixed-Slot Arena Sum -/

/-- Stigmergic stone-glyph inscription step `(1 - w) * g + w * clipVal (-1) 1 sig`. -/
noncomputable def stoneGlyphInscribeStep (g sig w : ℝ) : ℝ :=
  (1 - w) * g + w * clipVal (-1) 1 sig

/-- **Stone-Glyph `[-1, 1]` Enclosure & `W1` Quiescent Permanence:** `stoneGlyphInscribeStep` stays in
`[-1, 1]` for all `w ∈ [0, 1]` and leaves carved glyphs identically unchanged when `w = 0`. -/
theorem stoneGlyphInscribeStep_mem_Icc_and_rest_stationary
    (g sig w : ℝ) (hg : -1 ≤ g ∧ g ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    (-1 ≤ stoneGlyphInscribeStep g sig w ∧ stoneGlyphInscribeStep g sig w ≤ 1) ∧
      stoneGlyphInscribeStep g sig 0 = g := by
  unfold stoneGlyphInscribeStep
  have hc := clipVal_mem_Icc (-1) 1 sig (by norm_num)
  have h1w : 0 ≤ 1 - w := by linarith [hw.2]
  refine ⟨⟨?_, ?_⟩, by ring⟩
  · nlinarith [hg.1, hc.1, hw.1]
  · nlinarith [hg.2, hc.2, hw.1]

/-- **Ontology-Blind Glyph Channel Equivariance (`W4`):** `stoneGlyphInscribeStep` commutes identically
(`0` residual) with arbitrary `S_C` symbol-channel permutations. -/
theorem permVec_stoneGlyphInscribe_equivariant {C : ℕ}
    (σ : Equiv.Perm (Fin C)) (g sig : Fin C → ℝ) (w : ℝ) :
    (fun i => stoneGlyphInscribeStep (permVec σ g i) (permVec σ sig i) w) =
      permVec σ (fun i => stoneGlyphInscribeStep (g i) (sig i) w) := by
  funext i
  rfl

/-- **Fixed-Capacity OpenMP Arena Pool-Sum Identity:** Summing across pre-allocated capacity
`0 .. cap - 1` with indicator `k < n_pool` (`n_pool ≤ cap`) equals the exact `Finset.range n_pool` sum. -/
theorem arenaMaskedPoolSum_eq_exact_subset {cap : ℕ}
    (n_pool : ℕ) (hcap : n_pool ≤ cap) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range cap, if k < n_pool then u k else 0) =
      ∑ k ∈ Finset.range n_pool, u k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Physis.Developmental
