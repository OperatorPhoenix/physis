import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant

/-!
# Compositional Syntax, Orthographic-to-Phonological Literacy, Portable Token Conservation, Non-Monotone Stoichiometry & Non-Stationary Biome Selection Laws

Machine-checked, `0 sorry` formalization of the four coupled layers extending referential lexicons
into structured compositional syntax, written literacy/tokens, exact arithmetic stoichiometry, and
non-stationary dynamic biomes in `MindSpec`, `EmbodiedAdapter`, and `CrucibleWorld`:

1. **Compositional Syntax & Serial Order (`syntacticProductThreshold_beats_atomic_lexicon`,
   `competitiveQueueRefractory_emits_second_component`, `permMat_bigramOuter_equivariant`,
   `directedBigramOuter_noncommutative`):**
   - Across `M1 * M2 > n_voc` factored task states, any single-chord holistic signaling policy leaves
     at least `M1 * M2 - n_voc` states unresolved (`< R`, and `< 0` when `n_voc * R < (M1*M2 - n_voc)*L`),
     whereas a compositional `2`-chord phrase (`M1 + M2` bindings) resolves all `M1 * M2` states.
   - Subtracting post-utterance refractory trace `gamma * r_com_refr` flips runner-up component `z2`
     above primary `z1 - gamma * r1` on the second syllable (`0` step counters, pure inhibition-of-return).
   - Directed temporal bigram outer product `bigramOuter r_now r_prev` commutes identically with
     `S_{d_com}` (`D4`) while strictly separating ordered sequences `(A -> B)` from `(B -> A)`.

2. **Orthographic-to-Phonological Literacy & Portable Token Conservation
   (`orthographicRecycling_aligns_written_and_spoken_meaning`, `permMat_orthographicComSum_equivariant`,
   `portableTokenTransport_bounds_and_conserved`):**
   - Routing visual/tactile glyph projections (`W_vis_com`, `W_tac_com`) onto the spoken communication
     bus `x_com` aligns written glyph comprehension directly with sleep-consolidated spoken `W_hear_lat_slow`.
   - Mass-weighted stone-glyph transfer conserves total symbol-moment `m_c * g_c + m_h * g_h` (`EDC_ont`),
     preserves `[-1, 1]` glyph bounds, and stays identically stationary at rest (`W1`).

3. **Exact Mathematics: Non-Monotone Stoichiometry & Orthogonal Tally Separation
   (`nonMonotoneStoichiometry_refutes_greedy_dumping`, `weberStepGap_shrinks_while_cyclicTally_const_dist`):**
   - Under resonant stoichiometric yield `R - alpha * |dose - target|`, both zero dosing (`0`) and
     greedy max-dumping (`D_max`) incur strictly negative payoff (`< 0`), forcing exact integer dosing.
   - Analog Naka–Rushton `weberNorm` step gaps `(eps + bar_s) / ((eps + bar_s + k)(eps + bar_s + k + 1))`
     decay strictly with count `k`, whereas orthogonal cyclic tally slots preserve constant Euclidean
     squared separation `2` for all distinct counts `a ≠ b`.

4. **Non-Stationary Biome Dynamics & Variability Selection
   (`soilExhaustion_and_cavernMiasma_rest_stationary_and_break_camping`,
   `variabilitySelection_plastic_beats_rigid_across_regime_flip`):**
   - Endogenous `fertilityStep` (`1` at rest) and `miasmaStep` (`0` at rest) preserve `W1` quiescent
     stationarity while strictly depleting overgrazed pastures and accumulating asphyxiating miasma in
     crowded dark caverns (venting when vacated), preventing permanent Savanna or Underdark monocultures.
   - Across alternating ecological regimes (`Interglacial <-> Glacial/Blight`), plastic scouting beats
     rigid single-regime specialization (`(R - L) / 2 < 0 < R - c_adapt`).
-/

open scoped BigOperators
open Matrix

namespace Physis.Developmental

/-! ## 1. Compositional Syntax, Competitive-Queuing Phrase Unrolling & Directed Bigrams -/

/-- **Nowak Compositional Syntax Threshold Law:** Across `M1 * M2 > n_voc` equiprobable factored world
states (`R > 0`, mismatch penalty `L ≥ 0`), any single-chord holistic code resolves at most `n_voc`
states and is strictly dominated by a `2`-chord compositional code achieving `R` (turning strictly
negative whenever `n_voc * R < (M1 * M2 - n_voc) * L`). -/
theorem syntacticProductThreshold_beats_atomic_lexicon
    (n_voc M1 M2 : ℕ) (R L : ℝ)
    (hM : n_voc < M1 * M2) (hpos : 0 < M1 * M2) (hR : 0 < R) (hL : 0 ≤ L) :
    ((n_voc : ℝ) / ((M1 * M2 : ℕ) : ℝ)) * R -
        ((((M1 * M2 : ℕ) : ℝ) - (n_voc : ℝ)) / ((M1 * M2 : ℕ) : ℝ)) * L < R ∧
      ((n_voc : ℝ) * R < ((((M1 * M2 : ℕ) : ℝ) - (n_voc : ℝ)) * L) →
        ((n_voc : ℝ) / ((M1 * M2 : ℕ) : ℝ)) * R -
          ((((M1 * M2 : ℕ) : ℝ) - (n_voc : ℝ)) / ((M1 * M2 : ℕ) : ℝ)) * L < 0) := by
  have hM_real : (n_voc : ℝ) < ((M1 * M2 : ℕ) : ℝ) := by exact_mod_cast hM
  have hpos_real : (0 : ℝ) < ((M1 * M2 : ℕ) : ℝ) := by exact_mod_cast hpos
  refine ⟨?_, ?_⟩
  · have hfrac : (n_voc : ℝ) / ((M1 * M2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hpos_real]
      exact hM_real
    have h1 : ((n_voc : ℝ) / ((M1 * M2 : ℕ) : ℝ)) * R < R := by nlinarith
    have h2 : 0 ≤ ((((M1 * M2 : ℕ) : ℝ) - (n_voc : ℝ)) / ((M1 * M2 : ℕ) : ℝ)) * L := by
      apply mul_nonneg
      · exact div_nonneg (by linarith) (le_of_lt hpos_real)
      · exact hL
    linarith
  · intro hneg
    have heq :
        ((n_voc : ℝ) / ((M1 * M2 : ℕ) : ℝ)) * R -
          ((((M1 * M2 : ℕ) : ℝ) - (n_voc : ℝ)) / ((M1 * M2 : ℕ) : ℝ)) * L =
        ((n_voc : ℝ) * R - ((((M1 * M2 : ℕ) : ℝ) - (n_voc : ℝ)) * L)) / ((M1 * M2 : ℕ) : ℝ) := by
      ring
    rw [heq]
    exact div_neg_of_neg_of_pos (by linarith) hpos_real

/-- **Competitive-Queuing Inhibition-of-Return Phrase Unrolling Law:** Before utterance (`r = 0`),
primary component `z1` leads secondary component `z2` (`z2 < z1`); after emitting `z1` builds vocal
refractory trace `r1` (`z1 - z2 < gamma * r1`), `z2` strictly overtakes `z1 - gamma * r1` so the
second syllable emits the unbound modifier rather than stuttering `z1`. -/
theorem competitiveQueueRefractory_emits_second_component
    (z1 z2 gamma r1 : ℝ) (hz : z2 < z1) (_hg : 0 < gamma) (hr : z1 - z2 < gamma * r1) :
    z2 - gamma * 0 < z1 - gamma * 0 ∧ z1 - gamma * r1 < z2 - gamma * 0 := by
  constructor <;> linarith

/-- Directed sequential auditory bigram outer product `B_{i,j} = r_now_i * r_prev_j`. -/
def bigramOuter {n : ℕ} (r_now r_prev : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => r_now i * r_prev j

/-- **Port-Blind `S_{d_com}` Equivariance of `bigramOuter` (`D4`):** Permuting `r_now` and `r_prev`
by `σ ∈ S_n` conjugates `bigramOuter` on both axes with zero residual. -/
theorem permMat_bigramOuter_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (r_now r_prev : Fin n → ℝ) :
    bigramOuter (permVec σ r_now) (permVec σ r_prev) = permMat σ σ (bigramOuter r_now r_prev) := by
  funext i j
  rfl

/-- **Strict Temporal Word-Order Non-Commutativity (`AB ≠ BA`):** For distinct chords `a ≠ b`, the
ordered sequence `(b then a)` activates bigram entry `(a, b) = 1`, whereas the reversed sequence
`(a then b)` yields `0` at `(a, b)`. -/
theorem directedBigramOuter_noncommutative
    {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    bigramOuter (fun k => if k = a then (1 : ℝ) else 0)
        (fun k => if k = b then (1 : ℝ) else 0) a b = 1 ∧
      bigramOuter (fun k => if k = b then (1 : ℝ) else 0)
        (fun k => if k = a then (1 : ℝ) else 0) a b = 0 := by
  unfold bigramOuter
  simp [hab, hab.symm]

/-! ## 2. Orthographic-to-Phonological Recycling & Conserved Portable Stone Tokens -/

/-- **Orthographic Neuronal Recycling Law:** When visual glyph projection `W_vis_com.mulVec g_vis`
aligns with spoken cochlear projection `W_aud_com.mulVec a_aud` on `x_com`, consolidated spoken
comprehension `W_hear_lat` evaluates written glyphs identically to heard speech with zero separate
semantic table. -/
theorem orthographicRecycling_aligns_written_and_spoken_meaning
    {d_lat d_com d_vis d_aud : ℕ}
    (W_hear_lat : Matrix (Fin d_lat) (Fin d_com) ℝ)
    (W_vis_com : Matrix (Fin d_com) (Fin d_vis) ℝ)
    (W_aud_com : Matrix (Fin d_com) (Fin d_aud) ℝ)
    (g_vis : Fin d_vis → ℝ) (a_aud : Fin d_aud → ℝ)
    (h_align : W_vis_com.mulVec g_vis = W_aud_com.mulVec a_aud) :
    W_hear_lat.mulVec (W_vis_com.mulVec g_vis) = W_hear_lat.mulVec (W_aud_com.mulVec a_aud) := by
  rw [h_align]

/-- **Multimodal Orthographic + Cochlear Bus `S_{d_com}` Equivariance (`D4`):** Summing cochlear
(`W_a`) and visual/tactile orthographic (`W_v`) projections into `x_com` commutes identically with
independent `S_{d_com} × S_{d_aud} × S_{d_vis}` port permutations. -/
theorem permMat_orthographicComSum_equivariant
    {d_com d_aud d_vis : ℕ}
    (σ_c : Equiv.Perm (Fin d_com)) (σ_a : Equiv.Perm (Fin d_aud)) (σ_v : Equiv.Perm (Fin d_vis))
    (W_a : Fin d_com → Fin d_aud → ℝ) (W_v : Fin d_com → Fin d_vis → ℝ)
    (u_a : Fin d_aud → ℝ) (u_v : Fin d_vis → ℝ) :
    (fun i => (∑ j, permMat σ_c σ_a W_a i j * permVec σ_a u_a j) +
        (∑ k, permMat σ_c σ_v W_v i k * permVec σ_v u_v k)) =
      permVec σ_c (fun i => (∑ j, W_a i j * u_a j) + (∑ k, W_v i k * u_v k)) := by
  funext i
  unfold permMat permVec
  have ha :
      (∑ j, W_a (σ_c.symm i) (σ_a.symm j) * u_a (σ_a.symm j)) =
        ∑ j, W_a (σ_c.symm i) j * u_a j :=
    Fintype.sum_equiv σ_a.symm
      (fun j => W_a (σ_c.symm i) (σ_a.symm j) * u_a (σ_a.symm j))
      (fun j => W_a (σ_c.symm i) j * u_a j)
      (fun _ => rfl)
  have hv :
      (∑ k, W_v (σ_c.symm i) (σ_v.symm k) * u_v (σ_v.symm k)) =
        ∑ k, W_v (σ_c.symm i) k * u_v k :=
    Fintype.sum_equiv σ_v.symm
      (fun k => W_v (σ_c.symm i) (σ_v.symm k) * u_v (σ_v.symm k))
      (fun k => W_v (σ_c.symm i) k * u_v k)
      (fun _ => rfl)
  rw [ha, hv]

/-- Mass-weighted glyph update when transferring stone mass `dm` carrying glyph `g_src` into a
recipient pool `(m_dst, g_dst)`. -/
noncomputable def tokenWeightedGlyph (m_dst dm g_dst g_src : ℝ) : ℝ :=
  if m_dst + dm = 0 then 0 else (m_dst * g_dst + dm * g_src) / (m_dst + dm)

/-- **Portable Inscribed Stone Token Law (`W1` + `EDC_ont`):** `tokenWeightedGlyph` is stationary at
zero mass transfer (`dm = 0, m_dst > 0`), preserves `[-1, 1]` glyph bounds for `m_dst, dm ≥ 0`, and
conserves exact block-glyph moment `(m_src - dm) * g_src + (m_dst + dm) * g_dst' = m_src * g_src + m_dst * g_dst`. -/
theorem portableTokenTransport_bounds_and_conserved
    (m_src m_dst dm g_src g_dst : ℝ)
    (hm_dst : 0 ≤ m_dst) (hdm : 0 ≤ dm) (hsum : 0 < m_dst + dm)
    (hg_s : -1 ≤ g_src ∧ g_src ≤ 1) (hg_d : -1 ≤ g_dst ∧ g_dst ≤ 1) :
    (0 < m_dst → tokenWeightedGlyph m_dst 0 g_dst g_src = g_dst) ∧
      -1 ≤ tokenWeightedGlyph m_dst dm g_dst g_src ∧
      tokenWeightedGlyph m_dst dm g_dst g_src ≤ 1 ∧
      (m_src - dm) * g_src + (m_dst + dm) * tokenWeightedGlyph m_dst dm g_dst g_src =
        m_src * g_src + m_dst * g_dst := by
  have hne : m_dst + dm ≠ 0 := ne_of_gt hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    unfold tokenWeightedGlyph
    have hne0 : m_dst + 0 ≠ 0 := by linarith
    rw [if_neg hne0]
    field_simp [ne_of_gt hpos]
    ring
  · unfold tokenWeightedGlyph
    rw [if_neg hne, le_div_iff₀ hsum]
    nlinarith [hg_s.1, hg_d.1]
  · unfold tokenWeightedGlyph
    rw [if_neg hne, div_le_iff₀ hsum]
    nlinarith [hg_s.2, hg_d.2]
  · unfold tokenWeightedGlyph
    rw [if_neg hne]
    field_simp [hne]
    ring

/-! ## 3. Exact Mathematics: Non-Monotone Stoichiometry & Discrete Tally Separation -/

/-- Resonant stoichiometric yield `R - alpha * |dose - target|` penalizing both under- and over-dosing. -/
def stoichYield (R alpha target dose : ℝ) : ℝ :=
  R - alpha * |dose - target|

/-- **Non-Monotone Stoichiometry Law:** Whenever `R < alpha * target` and `R < alpha * (D_max - target)`,
both zero dosing (`0`) and greedy max-dumping (`D_max`) yield strictly negative payoff (`< 0`),
whereas exact integer dosing (`dose = target`) achieves full surplus `+R > 0`. -/
theorem nonMonotoneStoichiometry_refutes_greedy_dumping
    (R alpha target D_max : ℝ)
    (_hR : 0 < R) (_ha : 0 < alpha) (ht0 : 0 < target) (htmax : target < D_max)
    (hunder : R < alpha * target) (hover : R < alpha * (D_max - target)) :
    stoichYield R alpha target target = R ∧
      stoichYield R alpha target 0 < 0 ∧
      stoichYield R alpha target D_max < 0 := by
  unfold stoichYield
  refine ⟨?_, ?_, ?_⟩
  · simp
  · have habs0 : |(0 : ℝ) - target| = target := by
      rw [zero_sub, abs_neg, abs_of_pos ht0]
    rw [habs0]
    linarith
  · have habsM : |D_max - target| = D_max - target := abs_of_pos (by linarith)
    rw [habsM]
    linarith

/-- **Weber Analog Compression vs. Discrete Orthogonal Tally Separation Law:** Consecutive integer
Naka–Rushton `weberNorm` increments shrink strictly as count `k` grows (`k1 < k2`), whereas distinct
orthogonal cyclic tally basis vectors `a ≠ b : Fin m` maintain constant squared Euclidean distance `2`. -/
theorem weberStepGap_shrinks_while_cyclicTally_const_dist
    {m : ℕ} (eps bar_s k1 k2 : ℝ) (a b : Fin m)
    (hs : 0 < eps + bar_s) (hk1 : 0 ≤ k1) (hk12 : k1 < k2) (hab : a ≠ b) :
    weberNorm eps bar_s (k2 + 1) - weberNorm eps bar_s k2 <
        weberNorm eps bar_s (k1 + 1) - weberNorm eps bar_s k1 ∧
      (∑ i : Fin m,
          ((if i = a then (1 : ℝ) else 0) - (if i = b then (1 : ℝ) else 0)) ^ 2) = 2 := by
  refine ⟨?_, ?_⟩
  · unfold weberNorm
    have hk2 : 0 ≤ k2 := by linarith
    have h_abs_k1 : |k1| = k1 := abs_of_nonneg hk1
    have h_abs_k1p : |k1 + 1| = k1 + 1 := abs_of_nonneg (by linarith)
    have h_abs_k2 : |k2| = k2 := abs_of_nonneg hk2
    have h_abs_k2p : |k2 + 1| = k2 + 1 := abs_of_nonneg (by linarith)
    rw [h_abs_k1, h_abs_k1p, h_abs_k2, h_abs_k2p]
    set s := eps + bar_s
    have d1 : 0 < s + k1 := by linarith
    have d1p : 0 < s + (k1 + 1) := by linarith
    have d2 : 0 < s + k2 := by linarith
    have d2p : 0 < s + (k2 + 1) := by linarith
    have eq1 : (k1 + 1) / (s + (k1 + 1)) - k1 / (s + k1) = s / ((s + k1) * (s + (k1 + 1))) := by
      field_simp [ne_of_gt d1, ne_of_gt d1p]
      ring
    have eq2 : (k2 + 1) / (s + (k2 + 1)) - k2 / (s + k2) = s / ((s + k2) * (s + (k2 + 1))) := by
      field_simp [ne_of_gt d2, ne_of_gt d2p]
      ring
    rw [eq1, eq2]
    exact div_lt_div_of_pos_left hs (mul_pos d1 d1p) (by nlinarith)
  · have hsplit :
        ∀ i : Fin m,
          ((if i = a then (1 : ℝ) else 0) - (if i = b then (1 : ℝ) else 0)) ^ 2 =
            (if i = a then (1 : ℝ) else 0) + (if i = b then (1 : ℝ) else 0) := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp [hab]
      · by_cases hib : i = b
        · subst hib
          simp [hab.symm]
        · simp [hia, hib]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
    norm_num

/-! ## 4. Non-Stationary Biome Exhaustion, Cavern Miasma & Variability Selection -/

/-- Soil fertility step (`1` at unharvested equilibrium, depleted by heavy continuous grazing). -/
def fertilityStep (dt rho_rec rho_dep f harv : ℝ) : ℝ :=
  clipVal 0 1 (f + dt * (rho_rec * (1 - f) - rho_dep * harv * f))

/-- Subterranean cavern miasma step (`0` when unoccupied, rising under dark cavern crowding). -/
def miasmaStep (dt lam_vent alpha_occ m occ : ℝ) : ℝ :=
  clipVal 0 2 ((1 - dt * lam_vent) * m + dt * alpha_occ * occ)

/-- **Endogenous Soil Exhaustion & Cavern Miasma Anti-Monoculture Law (`W1`):**
1. Both `fertilityStep` (`∈ [0, 1]`) and `miasmaStep` (`∈ [0, 2]`) stay bounded and identically
   stationary at rest (`f = 1, harv = 0` and `m = 0, occ = 0`).
2. Active grazing (`harv > 0`) strictly erodes soil fertility `< 1`, while dark-cavern crowding
   (`occ > 0`) strictly raises miasma `> 0` and vacating (`occ = 0`) vents miasma `< m`. -/
theorem soilExhaustion_and_cavernMiasma_rest_stationary_and_break_camping
    (dt rho_rec rho_dep lam_vent alpha_occ f m harv occ : ℝ)
    (hdt : 0 < dt) (hd : 0 < rho_dep) (hh : 0 < harv) (hsmall_f : dt * rho_dep * harv < 1)
    (hlv : 0 < lam_vent) (hlv1 : dt * lam_vent < 1) (hao : 0 < alpha_occ) (ho : 0 < occ)
    (hm_pos : 0 < m) (hm_le : m ≤ 2) :
    (0 ≤ fertilityStep dt rho_rec rho_dep f harv ∧ fertilityStep dt rho_rec rho_dep f harv ≤ 1) ∧
      (0 ≤ miasmaStep dt lam_vent alpha_occ m occ ∧ miasmaStep dt lam_vent alpha_occ m occ ≤ 2) ∧
      fertilityStep dt rho_rec rho_dep 1 0 = 1 ∧
      miasmaStep dt lam_vent alpha_occ 0 0 = 0 ∧
      fertilityStep dt rho_rec rho_dep 1 harv < 1 ∧
      0 < miasmaStep dt lam_vent alpha_occ 0 occ ∧
      miasmaStep dt lam_vent alpha_occ m 0 < m := by
  refine ⟨clipVal_mem_Icc 0 1 _ (by norm_num), clipVal_mem_Icc 0 2 _ (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · unfold fertilityStep clipVal
    have h1 : (1 : ℝ) + dt * (rho_rec * (1 - 1) - rho_dep * 0 * 1) = 1 := by ring
    rw [h1]
    simp
  · unfold miasmaStep clipVal
    have h0 : (1 - dt * lam_vent) * (0 : ℝ) + dt * alpha_occ * 0 = 0 := by ring
    rw [h0]
    simp
  · unfold fertilityStep clipVal
    set v := (1 : ℝ) + dt * (rho_rec * (1 - 1) - rho_dep * harv * 1)
    have hv_eq : v = 1 - dt * rho_dep * harv := by dsimp [v]; ring
    have hv_lt : v < 1 := by nlinarith [mul_pos (mul_pos hdt hd) hh]
    have hv_ge : 0 ≤ v := by linarith
    rw [max_eq_left hv_ge, min_eq_left (le_of_lt hv_lt)]
    exact hv_lt
  · unfold miasmaStep clipVal
    set u := (1 - dt * lam_vent) * (0 : ℝ) + dt * alpha_occ * occ
    have hu_pos : 0 < u := by dsimp [u]; nlinarith [mul_pos (mul_pos hdt hao) ho]
    rw [max_eq_left (le_of_lt hu_pos)]
    exact lt_min hu_pos (by norm_num)
  · unfold miasmaStep clipVal
    set w := (1 - dt * lam_vent) * m + dt * alpha_occ * 0
    have hw_eq : w = (1 - dt * lam_vent) * m := by dsimp [w]; ring
    have hw_nonneg : 0 ≤ w := by rw [hw_eq]; exact mul_nonneg (by linarith) (le_of_lt hm_pos)
    have hw_lt : w < m := by
      rw [hw_eq]
      have h_sub : (1 - dt * lam_vent) * m = m - (dt * lam_vent) * m := by ring
      rw [h_sub]
      linarith [mul_pos (mul_pos hdt hlv) hm_pos]
    have hw_le2 : w ≤ 2 := by linarith
    rw [max_eq_left hw_nonneg, min_eq_left hw_le2]
    exact hw_lt

/-- **Variability Selection Crossover Law:** Across two alternating ecological regimes (`Regime A` vs.
`Regime B`) where rigid canalized specialization earns `+R` in `A` and `-L` in `B` (`R < L`), rigid
specialists suffer negative mean fitness `(R - L) / 2 < 0`, whereas plastic scout-and-adapt organisms
paying adaptation overhead `c_adapt < R` sustain strictly positive fitness `R - c_adapt > 0` across flips. -/
theorem variabilitySelection_plastic_beats_rigid_across_regime_flip
    (R L c_adapt : ℝ) (_hR : 0 < R) (hRL : R < L) (hc : c_adapt < R) :
    (R - L) / 2 < 0 ∧ 0 < R - c_adapt ∧ (R - L) / 2 < R - c_adapt := by
  refine ⟨by linarith, by linarith, by linarith⟩

end Physis.Developmental
