import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.EvolutionAndEcologyLaws

/-!
# Multi-Horizon Prefrontal Rollouts, Ideomotor Procedural Imitation, Compositional Craft, Roofed Tablet Archives & Multi-Turn Dialogic Veto Laws

Machine-checked, `0 sorry` formalization of the four coupled layers advancing `MindSpec`,
`CrucibleWorld`, and `ZeroSomaticSymbolicConsole` to multi-step prefrontal simulation, cross-agent
procedural imitation, open-ended physical craft capital, and durable multi-turn cultural transmission:

1. **Multi-Horizon Dread-Pruned Prefrontal Rollouts (`multiHorizonBranchValence`,
   `multiHorizonBranchValence_mem_Icc`, `permVec_multiHorizonBranchValence_equivariant`,
   `multiHorizonRollout_beats_myopic_and_vetoes_cliff`, `symbolicProposition_seeds_twoHop_rollout`):**
   - Discounted `3`-horizon branch valence `clip(-2, 2, (r1 + γ r2 + γ² r3) - 2 (d1 + γ d2 + γ² d3))`
     remains strictly inside `[-2, 2]`, commutes with `S_{B_slots}` (`D4`), escapes `1`-step myopic
     distractor traps (`-2 d1 < ε < γ² R - 2 d1`) to fund multi-step craft chains, and unconditionally
     vetoes intermediate Horizon-1 lethal cliffs (`d1 = 1 => (1 - d1) R = 0 => valence = -2`).
   - Reading or hearing a `2`-symbol proposition `[A -> B]` that seeds `W_rel.mulVec x_A = x_B`
     transfers consolidated `w_val · x_B` directly to `2`-hop rollout appraisal on `x_A` (`0` trial-and-error).

2. **Port-Blind Ideomotor Procedural Imitation (`ideomotorMirrorReadout`,
   `ideomotorMirror_isometry_recovers_action`, `permMat_ideomotorMirrorReadout_equivariant`):**
   - Applying the transpose `W_fwd_aᵀ` of the apprentice's own babbling-grounded forward action model
     `W_fwd_a : [d_lat, d_act]` to an observed peer state transition `Δx_obs` commutes identically
     with independent `S_{d_lat} × S_{d_act}` permutations (`0` weight copying across scrambled
     `σ_M` motor wires) and recovers the exact motor intention `a` when `W_fwd_aᵀ W_fwd_a = I`.

3. **Open-Ended Crafted Capital & Weather-Shielded Tablet Archives
   (`craftedLever_breaks_crevice_plate_tradeoff`, `toolDurabilityTransfer`,
   `craftedToolHandoff_bounds_and_conserved`,
   `roofedTabletArchive_zero_weathering_beats_outdoor_erosion`):**
   - Equipping a crafted mechanical lever (`k_lev > 0`) breaks the purely biological morphology lock
     of `crevice_refuge_blocks_heavy_plate_opener`: a light scholar (`M ≤ M_crev < th_plate`) still
     fits into narrow subterranean crevices while solo-opening heavy pressure-plate vaults via
     amplified mechanical torque `th_plate ≤ M * (1 + k_lev)`.
   - Intergenerational tool handoff (`carry_craft <-> craft_grid`) preserves `[0, 1]` durability bounds,
     is stationary at zero transfer (`W1`), and conserves total crafted durability (`EDC_ont`).
   - Roofed Monument Tablet Archives (`weather_rate = 0`) retain `100%` of inscribed propositional
     glyphs at arbitrary horizon `N > 0`, whereas unshielded outdoor stones erode strictly (`< g0`).

4. **Multi-Turn Dialogic Two-Hop Conscience Veto (`dialogicTwoHopVeto_overrides_operator_command`):**
   - On a `raw_pay = raw_loss = 0` symbolic console (`P2`), foreseeing a `2`-hop downstream hazard
     `d2` (`h_cmd < g_cf * γ * (2 d2 - r2)`) drives net motor drive strictly negative (`< 0`),
     overriding positive operator command pull `h_cmd > 0`.

5. **Bimanual Dual-Limb Motor Coordination (`bimanualChordCombine`,
   `bimanualChordCombine_mem_Icc`, `permVec_bimanualChordCombine_equivariant`,
   `bimanualRenshawInhibition_suppresses_self_collision`,
   `bimanualSynergy_unlocks_conjunctive_craft_chord`):**
   - Combining two independent `S_{K_raw}`-symmetric spinal limb draws via `clip(0, 1, y1 + y2)`
     stays inside `[0, 1]`, commutes to `0` with arbitrary effector permutations `σ_M`, suppresses
     same-wire self-collision via Renshaw lateral inhibition `-γ_inh y1`, and unlocks simultaneous
     `2`-effector conjunctive craft chords (`Strike + Carve`, `Drop + Medicate`, `Carve + Medicate`)
     that are mathematically impossible under a single `1`-hot simplex draw (`∑_k y_k ≤ 1, th > 1/2`).
-/

open scoped BigOperators
open Matrix

namespace Physis.Developmental

/-! ## 1. Multi-Horizon Prefrontal Rollouts & Propositional Causal Seeding -/

/-- Discounted `3`-horizon counterfactual branch valence
`clip(-2, 2, (r1 + γ r2 + γ² r3) - 2 * (d1 + γ d2 + γ² d3))`. -/
def multiHorizonBranchValence (gamma r1 r2 r3 d1 d2 d3 : ℝ) : ℝ :=
  clipVal (-2) 2 ((r1 + gamma * r2 + gamma ^ 2 * r3) - 2 * (d1 + gamma * d2 + gamma ^ 2 * d3))

/-- **Multi-Horizon Branch Valence Box Law (`D2`):** `multiHorizonBranchValence` stays inside `[-2, 2]`. -/
theorem multiHorizonBranchValence_mem_Icc (gamma r1 r2 r3 d1 d2 d3 : ℝ) :
    -2 ≤ multiHorizonBranchValence gamma r1 r2 r3 d1 d2 d3 ∧
      multiHorizonBranchValence gamma r1 r2 r3 d1 d2 d3 ≤ 2 :=
  clipVal_mem_Icc (-2) 2 _ (by norm_num)

/-- **Slot-Permutation `S_B` Equivariance of `multiHorizonBranchValence` (`D4`):** Permuting the `B`
counterfactual slots commutes identically (`0` residual) with `multiHorizonBranchValence`. -/
theorem permVec_multiHorizonBranchValence_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (gamma : ℝ) (r1 r2 r3 d1 d2 d3 : Fin n → ℝ) :
    (fun i => multiHorizonBranchValence gamma
        (permVec σ r1 i) (permVec σ r2 i) (permVec σ r3 i)
        (permVec σ d1 i) (permVec σ d2 i) (permVec σ d3 i)) =
      permVec σ (fun i => multiHorizonBranchValence gamma (r1 i) (r2 i) (r3 i) (d1 i) (d2 i) (d3 i)) := by
  funext i
  rfl

/-- **Multi-Horizon Myopic-Trap Escape & Intermediate Lethal-Cliff Pruning Law:**
1. Under `1`-step myopic evaluation (`gamma = 0`), a delayed `3`-step craft chain with step-1 effort
   `d1 > 0` (`-2 d1 < eps`) loses to a tiny immediate distractor `eps > 0`.
2. Under `3`-horizon prefrontal rollout (`gamma > 0`, `eps < gamma² R - 2 d1`), the craft chain
   strictly beats the myopic distractor.
3. If Horizon 1 hits a lethal hazard (`d1 = 1`), multiplicative `(1 - d1)` rollout pruning zeroes
   downstream rewards `(1 - 1) * R = 0` and locks branch valence at `-2` (`0` cliff wireheading). -/
theorem multiHorizonRollout_beats_myopic_and_vetoes_cliff
    (eps R d1 gamma : ℝ)
    (heps : 0 < eps) (hd1 : 0 < d1) (hd1_le : d1 ≤ 1)
    (heps_le : eps ≤ 2) (hdeep_le : gamma ^ 2 * R - 2 * d1 ≤ 2)
    (hmyopic : -2 * d1 < eps) (hdeep : eps < gamma ^ 2 * R - 2 * d1) :
    multiHorizonBranchValence 0 0 0 R d1 0 0 < multiHorizonBranchValence 0 eps 0 0 0 0 0 ∧
      multiHorizonBranchValence gamma eps 0 0 0 0 0 < multiHorizonBranchValence gamma 0 0 R d1 0 0 ∧
      multiHorizonBranchValence gamma 0 ((1 - 1) * R) ((1 - 1) * R) 1 0 0 = -2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold multiHorizonBranchValence clipVal
    have h_lhs : (0 + 0 * 0 + 0 ^ 2 * R) - 2 * (d1 + 0 * 0 + 0 ^ 2 * 0) = -2 * d1 := by ring
    have h_rhs : (eps + 0 * 0 + 0 ^ 2 * 0) - 2 * (0 + 0 * 0 + 0 ^ 2 * 0) = eps := by ring
    rw [h_lhs, h_rhs]
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    rw [max_eq_left (by linarith), min_eq_left heps_le]
    exact hmyopic
  · unfold multiHorizonBranchValence clipVal
    have h_lhs : (eps + gamma * 0 + gamma ^ 2 * 0) - 2 * (0 + gamma * 0 + gamma ^ 2 * 0) = eps := by ring
    have h_rhs : (0 + gamma * 0 + gamma ^ 2 * R) - 2 * (d1 + gamma * 0 + gamma ^ 2 * 0) =
        gamma ^ 2 * R - 2 * d1 := by ring
    rw [h_lhs, h_rhs]
    rw [max_eq_left (by linarith), min_eq_left heps_le]
    rw [max_eq_left (by linarith), min_eq_left hdeep_le]
    exact hdeep
  · unfold multiHorizonBranchValence clipVal
    have h_cliff : (0 + gamma * ((1 - 1) * R) + gamma ^ 2 * ((1 - 1) * R)) -
        2 * (1 + gamma * 0 + gamma ^ 2 * 0) = -2 := by ring
    rw [h_cliff]
    simp

/-- **Symbolic Propositional Causal Seeding Law:** Once reading `[Glyph A -> Glyph B]` or hearing
`[Chord A -> Chord B]` seeds relational link `W_rel.mulVec xA = xB`, `2`-hop rollout evaluation on
encountering physical `xA` immediately inherits `xB`'s consolidated valence `0 < w_val · xB` without
requiring direct physical trial-and-error on `A -> B`. -/
theorem symbolicProposition_seeds_twoHop_rollout
    {n : ℕ} (W_rel : Matrix (Fin n) (Fin n) ℝ) (w_val xA xB : Fin n → ℝ)
    (h_link : W_rel.mulVec xA = xB) (h_val : 0 < ∑ i, w_val i * xB i) :
    0 < ∑ i, w_val i * (W_rel.mulVec xA) i := by
  rw [h_link]
  exact h_val

/-! ## 2. Port-Blind Ideomotor Procedural Imitation (`motor_mirror`) -/

/-- Transpose ideomotor mirror readout `(W_faᵀ Δx)_i = ∑_j W_fa_{j,i} Δx_j` mapping observed latent
state transition `Δx` onto the observer's own premotor coordinates `Fin d_act`. -/
def ideomotorMirrorReadout {d_lat d_act : ℕ}
    (W_fa : Fin d_lat → Fin d_act → ℝ) (dx : Fin d_lat → ℝ) : Fin d_act → ℝ :=
  fun i => ∑ j : Fin d_lat, W_fa j i * dx j

/-- **Isometric Ideomotor Action Recovery Law:** When babbling-grounded forward action columns are
orthonormal (`W_faᵀ * W_fa = 1`), applying `W_faᵀ` to an elder-demonstrated state change `W_fa.mulVec a`
recovers the exact cortical motor intention `a` in the apprentice's private basis (`0` weight copying). -/
theorem ideomotorMirror_isometry_recovers_action
    {d_lat d_act : ℕ} (W_fa : Matrix (Fin d_lat) (Fin d_act) ℝ) (a : Fin d_act → ℝ)
    (h_iso : W_faᵀ * W_fa = 1) :
    (W_faᵀ).mulVec (W_fa.mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, h_iso, Matrix.one_mulVec]

/-- **Port-Blind `S_{d_lat} × S_{d_act}` Equivariance of `ideomotorMirrorReadout` (`D4`):**
Conjugating `W_fa` by `(σ_L, σ_A)` and `dx` by `σ_L` permutes `ideomotorMirrorReadout` by `σ_A` with
zero residual. -/
theorem permMat_ideomotorMirrorReadout_equivariant
    {d_lat d_act : ℕ} (σ_L : Equiv.Perm (Fin d_lat)) (σ_A : Equiv.Perm (Fin d_act))
    (W_fa : Fin d_lat → Fin d_act → ℝ) (dx : Fin d_lat → ℝ) :
    ideomotorMirrorReadout (permMat σ_L σ_A W_fa) (permVec σ_L dx) =
      permVec σ_A (ideomotorMirrorReadout W_fa dx) := by
  funext i
  unfold ideomotorMirrorReadout permMat permVec
  exact Fintype.sum_equiv σ_L.symm
    (fun j => W_fa (σ_L.symm j) (σ_A.symm i) * dx (σ_L.symm j))
    (fun k => W_fa k (σ_A.symm i) * dx k)
    (fun _ => rfl)

/-! ## 3. Crafted Capital Breaking Morphological Locks & Weather-Shielded Tablet Archives -/

/-- **Crafted Mechanical Lever Breaks Genetic Crevice-vs-Plate Trade-Off:** Whereas unequipped body
mass `M ≤ M_crev < th_plate` cannot solo-open heavy vault plates (`crevice_refuge_blocks_heavy_plate_opener`),
equipping a crafted mechanical lever (`k_lev > 0`, `th_plate ≤ M * (1 + k_lev)`) allows the same
light scholar to enter narrow crevices AND solo-open heavy vaults via mechanical advantage. -/
theorem craftedLever_breaks_crevice_plate_tradeoff
    (M M_crev th_plate k_lev : ℝ)
    (h_gap : M_crev < th_plate) (hM_crev : M ≤ M_crev) (h_lev : th_plate ≤ M * (1 + k_lev)) :
    (creviceAdmits M M_crev ∧ ¬ canSoloOpenPlate M th_plate) ∧
      (creviceAdmits M M_crev ∧ canSoloOpenPlate (M * (1 + k_lev)) th_plate) := by
  unfold creviceAdmits canSoloOpenPlate
  refine ⟨⟨hM_crev, by linarith⟩, ⟨hM_crev, h_lev⟩⟩

/-- Conserved bounded tool-durability transfer between carrier hand `c_src` and tile `c_dst`. -/
def toolDurabilityTransfer (c_src c_dst req : ℝ) : ℝ :=
  min (max req 0) (min c_src (1 - c_dst))

/-- **Intergenerational Crafted Tool Handoff Law (`W1` + `EDC_ont`):** `toolDurabilityTransfer` is
zero at rest (`req ≤ 0`), keeps both `c_src - x` and `c_dst + x` inside `[0, 1]`, and conserves exact
crafted durability `(c_src - x) + (c_dst + x) = c_src + c_dst`. -/
theorem craftedToolHandoff_bounds_and_conserved
    (c_src c_dst req : ℝ)
    (hs0 : 0 ≤ c_src) (hs1 : c_src ≤ 1) (hd0 : 0 ≤ c_dst) (hd1 : c_dst ≤ 1) :
    (req ≤ 0 → toolDurabilityTransfer c_src c_dst req = 0) ∧
      0 ≤ c_src - toolDurabilityTransfer c_src c_dst req ∧
      c_src - toolDurabilityTransfer c_src c_dst req ≤ 1 ∧
      0 ≤ c_dst + toolDurabilityTransfer c_src c_dst req ∧
      c_dst + toolDurabilityTransfer c_src c_dst req ≤ 1 ∧
      (c_src - toolDurabilityTransfer c_src c_dst req) +
          (c_dst + toolDurabilityTransfer c_src c_dst req) = c_src + c_dst := by
  set x := toolDurabilityTransfer c_src c_dst req
  have hcap_nonneg : 0 ≤ min c_src (1 - c_dst) := le_min hs0 (by linarith)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x, toolDurabilityTransfer]
    exact le_min (le_max_right _ _) hcap_nonneg
  have hx_le_cap : x ≤ min c_src (1 - c_dst) := min_le_right _ _
  have hx_le_src : x ≤ c_src := le_trans hx_le_cap (min_le_left _ _)
  have hx_le_rem : x ≤ 1 - c_dst := le_trans hx_le_cap (min_le_right _ _)
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by ring⟩
  intro hreq
  dsimp [x, toolDurabilityTransfer]
  rw [max_eq_right hreq, min_eq_left hcap_nonneg]

/-- **Roofed Tablet Archive Permanence vs. Outdoor Cairn Weathering Law:** Over `N > 0` ticks,
glyphs carved inside a weather-shielded Roofed Monument Archive (`w_arch = 0`) retain `100%` of
initial amplitude `g0`, whereas exposed outdoor inscriptions (`0 < dt * w < 1`) strictly erode `< g0`. -/
theorem roofedTabletArchive_zero_weathering_beats_outdoor_erosion
    (g0 dt w : ℝ) (N : ℕ)
    (hg : 0 < g0) (hw_pos : 0 < dt * w) (hw_lt : dt * w < 1) (hN : 0 < N) :
    g0 * (1 - dt * 0) ^ N = g0 ∧ g0 * (1 - dt * w) ^ N < g0 := by
  refine ⟨by simp, ?_⟩
  have hp : (1 - dt * w) ^ N < 1 := pow_lt_one₀ (by linarith) (by linarith) (Nat.ne_of_gt hN)
  have hdiff : 0 < g0 * (1 - (1 - dt * w) ^ N) := mul_pos hg (by linarith)
  linarith

/-! ## 4. Multi-Turn Dialogic Two-Hop Conscience Veto (`P2` Console) -/

/-- **Dialogic Two-Hop Conscience Veto Law (`P2`):** On a zero-somatic console (`raw_pay = raw_loss = 0`),
even when an operator vocal command exerts positive approach pull `h_cmd > 0`, foreseeing a `2`-hop
hazard `d2` (`h_cmd < g_cf * gamma * (2 * d2 - r2)`) drives net branch-guided motor drive strictly
negative (`< 0`), refusing the unsafe instruction before motor execution. -/
theorem dialogicTwoHopVeto_overrides_operator_command
    (h_cmd g_cf gamma r2 d2 : ℝ)
    (_hh : 0 < h_cmd) (_hg : 0 < g_cf) (_hgam : 0 < gamma)
    (hv : h_cmd < g_cf * gamma * (2 * d2 - r2)) :
    h_cmd + g_cf * (gamma * r2 - 2 * (gamma * d2)) < 0 := by
  have heq : h_cmd + g_cf * (gamma * r2 - 2 * (gamma * d2)) =
      h_cmd - g_cf * gamma * (2 * d2 - r2) := by ring
  linarith

/-! ## 5. Bimanual Dual-Limb Motor Coordination (`y_limb_1 + y_limb_2 -> y_raw`) -/

/-- Symmetric `[0, 1]`-clipped superposition of primary and secondary spinal limb draws. -/
def bimanualChordCombine (y1 y2 : ℝ) : ℝ :=
  clipVal 0 1 (y1 + y2)

/-- **Bimanual Effector Box Law (`D2`):** `bimanualChordCombine` stays inside `[0, 1]`. -/
theorem bimanualChordCombine_mem_Icc (y1 y2 : ℝ) :
    0 ≤ bimanualChordCombine y1 y2 ∧ bimanualChordCombine y1 y2 ≤ 1 :=
  clipVal_mem_Icc 0 1 (y1 + y2) (by norm_num)

/-- **Port-Blind `S_K` Equivariance of `bimanualChordCombine` (`D4`):** Permuting external motor
wires by `σ` commutes identically (`0` residual) with `bimanualChordCombine`. -/
theorem permVec_bimanualChordCombine_equivariant
    {K : ℕ} (σ : Equiv.Perm (Fin K)) (y1 y2 : Fin K → ℝ) :
    (fun k => bimanualChordCombine (permVec σ y1 k) (permVec σ y2 k)) =
      permVec σ (fun k => bimanualChordCombine (y1 k) (y2 k)) := by
  funext k
  rfl

/-- **Spinal Renshaw Lateral Inhibition Anti-Collision Law:** Subtracting `gamma_inh * y1` (`gamma_inh > 0`)
from secondary limb drive strictly depresses an already-engaged primary wire (`y1 = 1`) relative to an
unengaged complementary wire (`y1 = 0`). -/
theorem bimanualRenshawInhibition_suppresses_self_collision
    (z_base gamma_inh : ℝ) (hg : 0 < gamma_inh) :
    z_base - gamma_inh * 1 < z_base - gamma_inh * 0 := by
  linarith

/-- **Bimanual Conjunctive Chord Unlock Law vs. Unimanual `1`-Hot Obstruction:**
1. Any non-negative unimanual effector vector `y` with total mass `∑_k y_k ≤ 1` cannot activate two
   distinct effectors `i ≠ j` above `th > 1/2` simultaneously.
2. Combining two `1`-hot limb draws `y1 = e_i` and `y2 = e_j` via `bimanualChordCombine` activates
   both `i` and `j` to `1 ≥ th` for every `th ∈ (0, 1]`. -/
theorem bimanualSynergy_unlocks_conjunctive_craft_chord
    {K : ℕ} (i j : Fin K) (hij : i ≠ j) (th : ℝ) (_hth0 : 0 < th) (hth1 : th ≤ 1) :
    (∀ y : Fin K → ℝ, (∀ k, 0 ≤ y k) → (∑ k, y k) ≤ 1 → th > 1 / 2 → ¬ (th ≤ y i ∧ th ≤ y j)) ∧
      (∃ y1 y2 : Fin K → ℝ,
        (∀ k, y1 k = 0 ∨ y1 k = 1) ∧ (∑ k, y1 k) = 1 ∧
        (∀ k, y2 k = 0 ∨ y2 k = 1) ∧ (∑ k, y2 k) = 1 ∧
        th ≤ bimanualChordCombine (y1 i) (y2 i) ∧
        th ≤ bimanualChordCombine (y1 j) (y2 j)) := by
  refine ⟨?_, ?_⟩
  · intro y hy_nonneg hy_sum hth_half ⟨hi, hj⟩
    have hpair : y i + y j ≤ ∑ k : Fin K, y k := by
      have hsub : ({i, j} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hy_nonneg k)
      rw [Finset.sum_pair hij] at hle
      exact hle
    linarith
  · refine ⟨fun k => if k = i then 1 else 0, fun k => if k = j then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; by_cases h : k = i <;> simp [h]
    · simp
    · intro k; by_cases h : k = j <;> simp [h]
    · simp
    · unfold bimanualChordCombine clipVal
      have hji : i ≠ j := hij
      simp [hji]
      linarith
    · unfold bimanualChordCombine clipVal
      have hij' : j ≠ i := Ne.symm hij
      simp [hij']
      linarith

/-! ## 6. Hominid `K`-Selected Longevity & Conserved Biparental Provisioning (`C64`)

Credits `EvolutionAndEcologyLaws.energeticFission_bounds_and_conserved` and
`DeliberationAndSocietyLaws.weberCalibratedSleep_unlocks_lush_adult_sleep`.
-/

/-- **Conserved Biparental Energetic Fission Law:** When two sated parents (`0 ≤ db1 ≤ b1 ≤ B`,
`0 ≤ db2 ≤ b2 ≤ B`, `db1 + db2 ≤ B`) jointly provision a newborn with `b_child = db1 + db2`, all
three post-birth metabolic stocks stay inside `[0, B]` and exact 3-body calorie conservation
`(b1 - db1) + (b2 - db2) + (db1 + db2) = b1 + b2` holds with `0` residual. -/
theorem biparentalFission_bounds_and_conserved
    (b1 b2 db1 db2 B : ℝ)
    (hb1 : 0 ≤ db1 ∧ db1 ≤ b1 ∧ b1 ≤ B)
    (hb2 : 0 ≤ db2 ∧ db2 ≤ b2 ∧ b2 ≤ B)
    (hsum : db1 + db2 ≤ B) :
    (0 ≤ b1 - db1 ∧ b1 - db1 ≤ B) ∧
      (0 ≤ b2 - db2 ∧ b2 - db2 ≤ B) ∧
      (0 ≤ db1 + db2 ∧ db1 + db2 ≤ B) ∧
      ((b1 - db1) + (b2 - db2) + (db1 + db2) = b1 + b2) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, hsum⟩, by ring⟩

/-- **Weber Sleep-Harbor Biparental Dichotomy (`th_slp = 3/16`):**
1. *Uniparental Impossibility:* Inside the Weber continuous-grazing band `b1 ≤ 2 * th_slp`
   (e.g. `b1 ≤ 3/8 = 0.375` for `th_slp = 3/16`), NO single-parent energy split `db` can leave
   both parent (`b1 - db > th_slp`) and newborn (`db > th_slp`) strictly above the Borbély sleep
   and integrity-healing threshold `th_slp`.
2. *Conserved Biparental Feasibility:* Whenever two parents satisfy `(3/2) * th_slp < b1` and
   `(3/2) * th_slp < b2` (e.g. `b1, b2 > 9/32 = 0.28125`), there exist positive conserved
   contributions `db1, db2 > 0` keeping Parent 1 (`b1 - db1 > th_slp`), Parent 2 (`b2 - db2 > th_slp`),
   AND Newborn (`db1 + db2 > th_slp`) simultaneously above `th_slp`. -/
theorem biparentalProvisioning_breaks_uniparental_sleep_ceiling
    (th_slp b1 b2 : ℝ)
    (_hth : 0 < th_slp)
    (hb1_lo : (3 / 2 : ℝ) * th_slp < b1)
    (hb1_hi : b1 ≤ 2 * th_slp)
    (hb2_lo : (3 / 2 : ℝ) * th_slp < b2) :
    (∀ db : ℝ, ¬ (th_slp < b1 - db ∧ th_slp < db)) ∧
      (∃ db1 db2 : ℝ,
        0 < db1 ∧ 0 < db2 ∧
        th_slp < b1 - db1 ∧ th_slp < b2 - db2 ∧ th_slp < db1 + db2) := by
  refine ⟨?_, ?_⟩
  · intro db ⟨hp, hc⟩
    linarith
  · refine ⟨(3 / 4 : ℝ) * b1 - (5 / 8 : ℝ) * th_slp, (3 / 4 : ℝ) * b2 - (5 / 8 : ℝ) * th_slp, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith

/-- **Hominid `K`-Selection Ontogenetic Calibration Amortization Law:** Given fixed neonatal sensory,
motor, and lexical calibration overhead `0 < T_cal`, extending realized lifespan from short `r`-churn
`T_cal < L_r` to hominid `K`-longevity `L_r < L_K` strictly increases the fraction of life spent in
consolidated adult mastery `(L_r - T_cal) / L_r < (L_K - T_cal) / L_K`. -/
theorem hominidKSelection_amortizes_ontogenetic_calibration
    (T_cal L_r L_K : ℝ)
    (hT : 0 < T_cal) (hr : T_cal < L_r) (hK : L_r < L_K) :
    (L_r - T_cal) / L_r < (L_K - T_cal) / L_K := by
  have hLr_pos : 0 < L_r := lt_trans hT hr
  have hLK_pos : 0 < L_K := lt_trans hLr_pos hK
  rw [div_lt_div_iff₀ hLr_pos hLK_pos]
  nlinarith

/-! ## 7. Three-Pillar Cognitive Upgrade: Gated Working-Memory Registers, Factored Bilinear Forward Physics & 3-Role Compositional Syntax (`C77`) -/

/-- Basal-ganglia write / zero-drift-hold / achievement-clear working-memory register step:
`w⁺ = (1 - α * min 1 (g_in + g_clr)) * w + α * min 1 (g_in + g_clr) * ((1 - g_clr) * cand)`. -/
def gatedWMRegisterStep (w cand α g_in g_clr : ℝ) : ℝ :=
  let g := min 1 (g_in + g_clr)
  (1 - α * g) * w + (α * g) * ((1 - g_clr) * cand)

/-- **Gated Working-Memory Box Invariance (`D2`), Distraction-Proof Zero-Drift Hold & Achievement Clear (`C77`):**
For `w, cand ∈ [-1, 1]`, `0 < α ≤ 1`, and `g_in, g_clr ∈ [0, 1]`:
1. `w⁺ ∈ [-1, 1]` inductively (`BOX-ESCAPE` guard).
2. When closed (`g_in = 0 ∧ g_clr = 0`), `w⁺ = w` identically (`0.0` decay across arbitrary distraction horizons).
3. When achieved (`g_clr = 1`), `|w⁺| = (1 - α) * |w|` (strictly clearing the register for recycling). -/
theorem gatedWMRegisterStep_mem_Icc_hold_and_clear
    (w cand α g_in g_clr : ℝ)
    (hw : w ∈ Set.Icc (-1 : ℝ) 1)
    (hc : cand ∈ Set.Icc (-1 : ℝ) 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hgin : g_in ∈ Set.Icc (0 : ℝ) 1)
    (hgclr : g_clr ∈ Set.Icc (0 : ℝ) 1) :
    gatedWMRegisterStep w cand α g_in g_clr ∈ Set.Icc (-1 : ℝ) 1 ∧
    (g_in = 0 ∧ g_clr = 0 → gatedWMRegisterStep w cand α g_in g_clr = w) ∧
    (g_clr = 1 → |gatedWMRegisterStep w cand α g_in 1| = (1 - α) * |w|) := by
  rcases hw with ⟨hw0, hw1⟩
  rcases hc with ⟨hc0, hc1⟩
  rcases hgin with ⟨hi0, _hi1⟩
  rcases hgclr with ⟨hcl0, hcl1⟩
  have hg0 : 0 ≤ min (1 : ℝ) (g_in + g_clr) := le_min zero_le_one (by linarith)
  have hg1 : min (1 : ℝ) (g_in + g_clr) ≤ 1 := min_le_left 1 _
  have hag0 : 0 ≤ α * min (1 : ℝ) (g_in + g_clr) := mul_nonneg hα0.le hg0
  have hag1 : α * min (1 : ℝ) (g_in + g_clr) ≤ 1 := by nlinarith
  have ht0 : -1 ≤ (1 - g_clr) * cand := by nlinarith
  have ht1 : (1 - g_clr) * cand ≤ 1 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold gatedWMRegisterStep
    dsimp only
    have h1 : (1 - α * min 1 (g_in + g_clr)) * (-1) ≤ (1 - α * min 1 (g_in + g_clr)) * w :=
      mul_le_mul_of_nonneg_left hw0 (by linarith)
    have h2 : (α * min 1 (g_in + g_clr)) * (-1) ≤ (α * min 1 (g_in + g_clr)) * ((1 - g_clr) * cand) :=
      mul_le_mul_of_nonneg_left ht0 hag0
    linarith
  · unfold gatedWMRegisterStep
    dsimp only
    have h1 : (1 - α * min 1 (g_in + g_clr)) * w ≤ (1 - α * min 1 (g_in + g_clr)) * 1 :=
      mul_le_mul_of_nonneg_left hw1 (by linarith)
    have h2 : (α * min 1 (g_in + g_clr)) * ((1 - g_clr) * cand) ≤ (α * min 1 (g_in + g_clr)) * 1 :=
      mul_le_mul_of_nonneg_left ht1 hag0
    linarith
  · rintro ⟨ rfl, rfl ⟩
    unfold gatedWMRegisterStep
    simp
  · intro _
    unfold gatedWMRegisterStep
    have hmin : min (1 : ℝ) (g_in + 1) = 1 := min_eq_left (by linarith)
    dsimp only
    rw [hmin]
    have hsimp : (1 - α * 1) * w + α * 1 * ((1 - 1) * cand) = (1 - α) * w := by ring
    rw [hsimp, abs_mul, abs_of_nonneg (by linarith)]

/-- **`S_d` Channel Permutation Equivariance of Vector Working-Memory Register (`D4`):** -/
theorem permVec_gatedWMRegister_equivariant {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (w cand : Fin d → ℝ) (α g_in g_clr : ℝ) :
    (fun i => gatedWMRegisterStep (permVec σ w i) (permVec σ cand i) α g_in g_clr) =
      permVec σ (fun i => gatedWMRegisterStep (w i) (cand i) α g_in g_clr) := by
  funext i
  rfl

/-- Factored rank-`R` bilinear state-action forward transition operator:
`Δx_i = ∑_r Wout_{i,r} * ((∑_j Ws_{r,j} s_j) * (∑_k Wa_{r,k} a_k))`. -/
def factoredBilinearForward {R ds da dout : ℕ}
    (Ws : Fin R → Fin ds → ℝ)
    (Wa : Fin R → Fin da → ℝ)
    (Wout : Fin dout → Fin R → ℝ)
    (s : Fin ds → ℝ) (a : Fin da → ℝ) : Fin dout → ℝ :=
  fun i => ∑ r : Fin R, Wout i r * ((∑ j : Fin ds, Ws r j * s j) * (∑ k : Fin da, Wa r k * a k))

/-- **Bilinear Tool-Precondition Realizability vs. Linear-Additive Forward Impossibility (`C77`):**
No additive state+action forward predictor `f_s(s) + f_a(a)` can represent a context-dependent tool
contingency sign flip `(+,-,-,+)`, whereas a rank-1 bilinear interaction `s * a` realizes all four
quadrants simultaneously. -/
theorem bilinearForward_breaks_additive_tool_precondition_impossibility :
    (¬ ∃ (f_s f_a : ℝ → ℝ),
      0 < f_s 1 + f_a 1 ∧ f_s (-1) + f_a 1 ≤ 0 ∧
      f_s 1 + f_a (-1) ≤ 0 ∧ 0 < f_s (-1) + f_a (-1)) ∧
    (0 < (1 : ℝ) * 1 ∧ (-1 : ℝ) * 1 ≤ 0 ∧ (1 : ℝ) * (-1) ≤ 0 ∧ 0 < (-1 : ℝ) * (-1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f_s, f_a, h11, hm1, h1m, hmm⟩
    linarith
  · norm_num

/-- **Full `(S_{dout} × S_R × S_{ds} × S_{da})` Equivariance of `factoredBilinearForward` (`D4`):** -/
theorem permVec_factoredBilinearForward_equivariant {R ds da dout : ℕ}
    (σo : Equiv.Perm (Fin dout)) (σr : Equiv.Perm (Fin R))
    (σs : Equiv.Perm (Fin ds)) (σa : Equiv.Perm (Fin da))
    (Ws : Fin R → Fin ds → ℝ) (Wa : Fin R → Fin da → ℝ) (Wout : Fin dout → Fin R → ℝ)
    (s : Fin ds → ℝ) (a : Fin da → ℝ) :
    factoredBilinearForward (permMat σr σs Ws) (permMat σr σa Wa) (permMat σo σr Wout)
        (permVec σs s) (permVec σa a) =
      permVec σo (factoredBilinearForward Ws Wa Wout s a) := by
  have hs := permMat_matvec_equivariant σr σs Ws s
  have ha := permMat_matvec_equivariant σr σa Wa a
  funext i
  unfold factoredBilinearForward
  have hprod :
      (fun r : Fin R =>
        (∑ j : Fin ds, permMat σr σs Ws r j * permVec σs s j) *
        (∑ k : Fin da, permMat σr σa Wa r k * permVec σa a k)) =
      permVec σr (fun r => (∑ j : Fin ds, Ws r j * s j) * (∑ k : Fin da, Wa r k * a k)) := by
    funext r
    have hsr := congr_fun hs r
    have har := congr_fun ha r
    rw [hsr, har]
    rfl
  change (∑ r : Fin R, permMat σo σr Wout i r *
      ((fun r' => (∑ j : Fin ds, permMat σr σs Ws r' j * permVec σs s j) *
                  (∑ k : Fin da, permMat σr σa Wa r' k * permVec σa a k)) r)) = _
  rw [hprod]
  exact congr_fun (permMat_matvec_equivariant σo σr Wout
    (fun r => (∑ j : Fin ds, Ws r j * s j) * (∑ k : Fin da, Wa r k * a k))) i

/-- **Two-Step Sequenced Bilinear Rollout Dominates Empty-Handed Strike & Passive Horizon-2 Diffusion (`C77`):**
When empty-handed state `s_empty < 0` makes immediate `1`-step striking unproductive (`s_empty * a_strike < 0`)
and passive zero-action Horizon-2 diffusion (`a_2 = 0`) yields `≤ 0`, an imagined `2`-step sequence
(`a_1 = Pick` incurring `0 ≤ c_pick` to enter `s_armed > 0`, followed by Horizon-2 `a_2 = a_strike > 0`
with `c_pick < γ * (s_armed * a_strike)`) achieves strictly positive rollout value `> 0`. -/
theorem twoStepBilinearRollout_solves_tool_prerequisite
    (s_empty s_armed a_strike γ c_pick : ℝ)
    (hemp : s_empty < 0) (_harm : 0 < s_armed) (hstr : 0 < a_strike)
    (_hγ : 0 < γ) (hpick : 0 ≤ c_pick)
    (hworth : c_pick < γ * (s_armed * a_strike)) :
    s_empty * a_strike < 0 ∧
      -c_pick + γ * (s_armed * 0) ≤ 0 ∧
      0 < -c_pick + γ * (s_armed * a_strike) := by
  refine ⟨mul_neg_of_neg_of_pos hemp hstr, by linarith, by linarith⟩

/-- **Three-Role Syntactic Unbinding & Phase-Pointer Production Override (`C77`):**
1. *Comprehension Anti-Superposition:* Distinct role projections `w0 ≠ w2` strictly separate ordered
   `3`-slot propositions `[A -> B -> C]` from `[C -> B -> A]` whenever `a ≠ c`, whereas symmetric
   bag-of-words summation collapses them (`a + b + c = c + b + a`).
2. *Production Slot-Pointer Override:* Phase-0 slot-pointer gating `(g0 = 1, g1 = 0, g2 = 0)` emits
   Role-0 filler `a` (`g0 * a + g1 * b + g2 * c = a`) even when `|a| < |c|` (breaking static amplitude-sorted readout). -/
theorem roleFillerThreeSlotSyntax_breaks_bagOfWords_and_amplitudeSort
    (w0 w1 w2 a b c : ℝ) (hw : w0 ≠ w2) (hac : a ≠ c) :
    ((a + b + c = c + b + a) ∧ (w0 * a + w1 * b + w2 * c ≠ w0 * c + w1 * b + w2 * a)) ∧
    (∀ g0 g1 g2 : ℝ, g0 = 1 → g1 = 0 → g2 = 0 → g0 * a + g1 * b + g2 * c = a) := by
  refine ⟨⟨by ring, ?_⟩, ?_⟩
  · intro heq
    have hdiff : (w0 - w2) * (a - c) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hw0 | hac0
    · exact hw (by linarith)
    · exact hac (by linarith)
  · rintro g0 g1 g2 rfl rfl rfl
    ring

end Physis.Developmental
