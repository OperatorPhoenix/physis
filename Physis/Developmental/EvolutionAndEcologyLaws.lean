import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.EmbodiedChartLaws
import Physis.Developmental.DeliberationAndSocietyLaws

/-!
# Multi-Niche Ecosystem Trade-Offs, Pressure-Plate Vaults, Encephalization Costs, Genomic-Bottleneck Priors & Conserved Evolution Laws

Machine-checked, `0 sorry` formalization of the multi-niche ecological trade-offs, physical puzzle
apertures, encephalization metabolic bounds, genomic-bottleneck developmental priors, epigenetic
transgenerational washout, conserved energetic birth fission, and conserved predator-carrion biomass
cycling laws governing `EmbodiedCommonsWorld` and `evolution.py` (`platform/ORGANISM_AND_WORLD_GUIDE.md`):

1. **Convex Trophic Budgets & Two-Niche Protected Coexistence (`no_super_generalist_under_convex_budget`,
   `two_niche_specialist_mutual_invasibility`):**
   - Under a convex digestive/anatomical budget `∑_k α_k ≤ 1` (`α_k ≥ 0`), any generalist allocating
     strictly positive weight `α_{j'} > 0` (`j' ≠ j`) earns strictly less than a specialist (`1 * R`)
     on niche `j` (`R > 0`), ruling out free max-all-stats super-organisms.
   - Across two distinct spatial biomes (e.g. open grazing meadows `R_meadow` vs. subterranean
     crevice roots `R_burrow`) with per-capita crowd rations `R_meadow / N_m` and `R_burrow / N_b`,
     whenever crowding pushes a resident niche below the rival biome's carrying flow, a specialist
     invading the rival biome achieves strictly higher per-capita intake, preventing global
     competitive exclusion.

2. **Body-Frame Crevice Refuge vs. Heavy Pressure-Plate Vaults (`crevice_refuge_blocks_heavy_plate_opener`,
   `pressurePlateGate_tool_or_dyad_opens`, `permVec_plateLoad_invariant`):**
   - When narrow burrow aperture `M_crev` is strictly smaller than stone-gate pressure-plate threshold
     `th_plate` (`M_crev < th_plate`), **no single body frame `M`** can both enter the subterranean
     crevice refuge (`M ≤ M_crev`) and solo-depress a vault pressure plate by body weight alone
     (`th_plate ≤ M`).
   - Light organisms (`M0 < th_plate`) nonetheless unlock stone-gate vaults via **two physical routes**:
     (a) **tool use** — dropping a conserved stone block `B_block ≥ th_plate` onto the plate so the
     gate stays open while the organism walks inside (`plateLoad B_block ![] ≥ th_plate`), or
     (b) **cooperative dyad** — standing together on the plate (`M0 + M1 ≥ th_plate`).
   - `plateLoad` commutes identically (`0` residual) with arbitrary `S_N` agent permutations.

3. **Encephalization & Body-Mass Basal Metabolic Laws (`basalBrainBodyCost`,
   `basalBrainBodyCost_strict_mono`, `encephalizationBasalCost_box_four_preserved`,
   `encephalization_complexity_crossover`):**
   - Credits `DeliberationAndSocietyLaws.weberCalibratedSleep_box_four_preserved` as the `c_base = 1`
     baseline and generalizes upper metabolic boundary preservation (`b ≤ 4` under `r_pay = 3/4` and
     integrity `I ∈ [0, 1]`) to `basalBrainBodyCost ≥ 15/16` across all valid frame masses `M ≥ M_min`,
     cortical widths `d_lat ≥ 8`, pool capacities `cap_pool ≥ 2`, and precocial gains `g_prec ≥ 0`.
   - Proves the **Encephalization Complexity Crossover**: small brains (`c_small < c_big`) achieve
     strictly higher net energetic surplus in simple habitats (`(3/4) Δy < Φ Δc`), whereas larger
     plastic brains dominate once habitat/puzzle complexity yields `(3/4) Δy > Φ Δc`.

4. **Genomic-Bottleneck Innate Priors, Precocial-vs-Altricial Reversal & Epigenetic Washout
   (`recombinedInnatePrior_mem_Icc`, `precocial_vs_altricial_reversal_tradeoff`,
   `epigeneticImprintStep_mem_Icc_and_contractive`):**
   - Parental germline crossover + mutation clamped to `[-B_init, B_init]` (`0 ≤ B_init ≤ B_box`)
     produces neonatal synaptic priors strictly inside `invariant_box` (`[-B_box, B_box]`) without
     copying adult episodic matrices.
   - Proves the **Precocial vs. Altricial Trade-Off**: an innate directional prior `w0 > 0` yields
     strictly positive `t = 0` competence in its ancestral niche (`1 * w0 > 0`) at the exact cost of
     strictly longer adaptation time `(w_target + w0) / η > w_target / η` when ecological
     contingencies invert.
   - Parental epigenetic stress/safety imprints contract geometrically by `1/2` per calm generation
     (`|epigeneticImprintStep epi 0| = (1/2) * |epi|`), guiding `1–2` generations without becoming
     irreversible Lamarckian weight copies.

5. **Conserved Endogenous Energetic Fission & Predator-Carrion Biomass Cycling
   (`energeticFission_bounds_and_conserved`, `trophicStrike_and_carrion_conserved`):**
   - Endogenous reproduction (`b_parent ≥ b_repro > delta_b > 0`) keeps parent and newborn stocks
     strictly inside `(0, 4)` while conserving metabolic energy `b_parent_next + b_child = b_parent`.
   - Carnivore strike / somatic mortality transfers `loss_prey` into carnivore intake `η * loss_prey`
     plus spatial `carrion_grid` deposition `(1 - η) * loss_prey` (`η ∈ [0, 1]`), preserving
     non-negativity of every pool and exact ecosystem biomass conservation.
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Convex Trophic Budgets & Protected Two-Niche Coexistence -/

/-- **No Super-Generalist Law:** Under a convex trophic/sensory allocation `∑_k α_k ≤ 1` (`α_k ≥ 0`),
splitting positive budget `α_{j'} > 0` onto any second niche `j' ≠ j` strictly reduces yield on
niche `j` (`R > 0`) below a pure specialist (`1 * R`). -/
theorem no_super_generalist_under_convex_budget {K : ℕ}
    (α : Fin K → ℝ) (j j' : Fin K) (R : ℝ)
    (hdistinct : j ≠ j') (hnonneg : ∀ k, 0 ≤ α k)
    (hsum : ∑ k : Fin K, α k ≤ 1) (hsplit : 0 < α j') (hR : 0 < R) :
    α j * R < 1 * R := by
  have hpair : α j + α j' ≤ ∑ k : Fin K, α k := by
    have hsub : ({j, j'} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
    rwa [Finset.sum_pair hdistinct] at hle
  have haj : α j < 1 := by linarith
  exact mul_lt_mul_of_pos_right haj hR

/-- **Two-Niche Mutual Invasibility (Anti-Competitive-Exclusion Law):** When crowding in Meadow
(`N_m > 0`) depresses per-capita meadow ration `R_meadow / N_m` below Burrow flow `R_burrow`, and
crowding in Burrow (`N_b > 0`) depresses `R_burrow / N_b` below `R_meadow`, rare specialists of
either niche strictly outperform the crowded resident population. -/
theorem two_niche_specialist_mutual_invasibility
    (R_meadow R_burrow N_m N_b : ℝ)
    (hNm : 0 < N_m) (hNb : 0 < N_b)
    (h_over_m : R_meadow < N_m * R_burrow)
    (h_over_b : R_burrow < N_b * R_meadow) :
    R_meadow / N_m < 1 * R_burrow ∧ R_burrow / N_b < 1 * R_meadow := by
  have h1 : R_meadow / N_m < 1 * R_burrow := by
    have hmul := mul_lt_mul_of_pos_right h_over_m (inv_pos.mpr hNm)
    have heq1 : R_meadow * N_m⁻¹ = R_meadow / N_m := (div_eq_mul_inv R_meadow N_m).symm
    have heq2 : N_m * R_burrow * N_m⁻¹ = 1 * R_burrow := by
      field_simp [ne_of_gt hNm]
    linarith
  have h2 : R_burrow / N_b < 1 * R_meadow := by
    have hmul := mul_lt_mul_of_pos_right h_over_b (inv_pos.mpr hNb)
    have heq1 : R_burrow * N_b⁻¹ = R_burrow / N_b := (div_eq_mul_inv R_burrow N_b).symm
    have heq2 : N_b * R_meadow * N_b⁻¹ = 1 * R_meadow := by
      field_simp [ne_of_gt hNb]
    linarith
  exact ⟨h1, h2⟩

/-! ## 2. Narrow Crevice Refuges & Pressure-Plate Stone-Gate Vaults -/

/-- Narrow subterranean crevice admittance predicate `M ≤ M_crev`. -/
def creviceAdmits (M M_crev : ℝ) : Prop := M ≤ M_crev

/-- Heavy pressure-plate solo body-weight trigger predicate `th_plate ≤ M`. -/
def canSoloOpenPlate (M th_plate : ℝ) : Prop := th_plate ≤ M

/-- **Morphological Refuge vs. Heavy-Plate Trade-Off:** Whenever `M_crev < th_plate`, no single body
frame `M` can simultaneously squeeze into narrow crevices and solo-depress a vault pressure plate
without a tool block or partner. -/
theorem crevice_refuge_blocks_heavy_plate_opener
    (M M_crev th_plate : ℝ) (hgap : M_crev < th_plate) :
    ¬ (creviceAdmits M M_crev ∧ canSoloOpenPlate M th_plate) := by
  rintro ⟨hc, hp⟩
  unfold creviceAdmits at hc
  unfold canSoloOpenPlate at hp
  linarith

/-- Total physical mass pressing on a pressure plate cell: placed block mass plus standing agents. -/
def plateLoad {N : ℕ} (B_block : ℝ) (masses : Fin N → ℝ) : ℝ :=
  B_block + ∑ i : Fin N, masses i

/-- **Vault Puzzle Equivalence (Tool Block or Cooperative Dyad):** A light organism (`M0 < th_plate`)
cannot open the gate alone without a block (`plateLoad 0 (fun _ : Fin 1 => M0) < th_plate`), yet
unlocks the vault either by dropping a stone block `B_block ≥ th_plate` onto the plate (`N = 0`
agents needed on the plate!) or by coordinating with a partner (`M0 + M1 ≥ th_plate`). -/
theorem pressurePlateGate_tool_or_dyad_opens
    (M0 M1 B_block th_plate : ℝ)
    (hsolo : M0 < th_plate) (htool : th_plate ≤ B_block) (hdyad : th_plate ≤ M0 + M1) :
    plateLoad 0 (fun _ : Fin 1 => M0) < th_plate ∧
      th_plate ≤ plateLoad B_block (fun _ : Fin 0 => (0 : ℝ)) ∧
      th_plate ≤ plateLoad 0 ![M0, M1] := by
  unfold plateLoad
  refine ⟨?_, ?_, ?_⟩
  · simp [hsolo]
  · simp [htool]
  · rw [Fin.sum_univ_two]
    dsimp
    linarith

/-- **Agent-Order Symmetry on Pressure Plates:** `plateLoad` commutes identically (`0` residual) with
arbitrary `S_N` agent permutations. -/
theorem permVec_plateLoad_invariant {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (B_block : ℝ) (masses : Fin N → ℝ) :
    plateLoad B_block (permVec σ masses) = plateLoad B_block masses := by
  unfold plateLoad permVec
  rw [Equiv.sum_comp σ.symm masses]

/-! ## 3. Encephalization & Body-Mass Basal Metabolic Cost Laws -/

/-- Basal metabolic burn `c_base` as an affine function of body frame mass `M`, cortical width
`d_lat`, recruitment capacity `cap_pool`, and innate precociality gain `g_prec`. -/
noncomputable def basalBrainBodyCost (M M_min d_lat cap_pool g_prec : ℝ) : ℝ :=
  (15 / 16 : ℝ) + (1 / 8) * (M - M_min) + (1 / 16) * ((d_lat - 8) / 8) +
    (1 / 32) * ((cap_pool - 2) / 2) + (1 / 16) * g_prec

/-- Strictly increasing body mass or cortical width strictly increases resting metabolic cost. -/
theorem basalBrainBodyCost_strict_mono
    (M1 M2 M_min d1 d2 cap_pool g_prec : ℝ)
    (hM : M1 ≤ M2) (hd : d1 ≤ d2) (hstrict : M1 < M2 ∨ d1 < d2) :
    basalBrainBodyCost M1 M_min d1 cap_pool g_prec <
      basalBrainBodyCost M2 M_min d2 cap_pool g_prec := by
  unfold basalBrainBodyCost
  rcases hstrict with hMs | hds <;> linarith

/-- **Universal `[0, 4]` Upper Metabolic Boundary Preservation Across Morphologies & Brain Tiers:**
For every valid genome (`M_min ≤ M`, `8 ≤ d_lat`, `2 ≤ cap_pool`, `0 ≤ g_prec`),
`basalBrainBodyCost ≥ 15/16`, so `(4/5) * effort ≥ (4/5) * (15/16) = 3/4 ≥ (3/4) * pay_bus`
holds at `b = 4` (`I ∈ [0, 1]`), generalizing `weberCalibratedSleep_box_four_preserved`. -/
theorem encephalizationBasalCost_box_four_preserved
    (dt M M_min d_lat cap_pool g_prec extra_eff pay_bus I : ℝ)
    (hdt : 0 ≤ dt) (hI0 : 0 ≤ I) (_hI1 : I ≤ 1)
    (hM : M_min ≤ M) (hd : 8 ≤ d_lat) (hp : 2 ≤ cap_pool)
    (hg : 0 ≤ g_prec) (hex : 0 ≤ extra_eff) (hpay : pay_bus ≤ 1) :
    let c_base := basalBrainBodyCost M M_min d_lat cap_pool g_prec
    (15 / 16 : ℝ) ≤ c_base ∧
      4 - dt * (jointMotiveForce I 4 1 * (c_base + extra_eff)) +
        dt * ((3 / 4 : ℝ) * (I * pay_bus)) ≤ 4 := by
  intro c_base
  have hc_ge : (15 / 16 : ℝ) ≤ c_base := by
    change (15 / 16 : ℝ) ≤ basalBrainBodyCost M M_min d_lat cap_pool g_prec
    unfold basalBrainBodyCost
    linarith
  refine ⟨hc_ge, ?_⟩
  unfold jointMotiveForce motiveForce
  have hphi : (4 : ℝ) / (4 + 1) = 4 / 5 := by norm_num
  rw [hphi]
  have hdtI : 0 ≤ dt * I := mul_nonneg hdt hI0
  have heff : (15 / 16 : ℝ) ≤ c_base + extra_eff := by linarith
  have hburn : (3 / 4 : ℝ) * (dt * I) ≤ dt * (I * (4 / 5) * (c_base + extra_eff)) := by
    nlinarith
  have hin : dt * ((3 / 4 : ℝ) * (I * pay_bus)) ≤ (3 / 4 : ℝ) * (dt * I) := by
    nlinarith
  linarith

/-- **Encephalization Complexity Crossover Law:** Given `c_small < c_big` and `Phi > 0`, a small
brain earns strictly higher net metabolic rate `(3/4) * y - Phi * c` in simple niches where cognitive
harvest gain satisfies `(3/4) * (y_big_simple - y_small) < Phi * (c_big - c_small)`, whereas a larger
brain strictly dominates in complex niches where `Phi * (c_big - c_small) < (3/4) * (y_big_rich - y_small)`. -/
theorem encephalization_complexity_crossover
    (c_small c_big y_small y_big_simple y_big_rich Phi : ℝ)
    (_hPhi : 0 < Phi) (_hc : c_small < c_big)
    (hsimple : (3 / 4 : ℝ) * (y_big_simple - y_small) < Phi * (c_big - c_small))
    (hrich : Phi * (c_big - c_small) < (3 / 4 : ℝ) * (y_big_rich - y_small)) :
    (3 / 4 : ℝ) * y_big_simple - Phi * c_big < (3 / 4 : ℝ) * y_small - Phi * c_small ∧
      (3 / 4 : ℝ) * y_small - Phi * c_small < (3 / 4 : ℝ) * y_big_rich - Phi * c_big := by
  exact ⟨by linarith, by linarith⟩

/-! ## 4. Genomic-Bottleneck Innate Priors, Precocial-vs-Altricial Trade-Off & Epigenetics -/

/-- Recombined + mutated germline developmental prior clamped into `[-B_init, B_init]`. -/
def recombinedInnatePrior (g1 g2 delta_mut t B_init : ℝ) : ℝ :=
  clipVal (-B_init) B_init (t * g1 + (1 - t) * g2 + delta_mut)

/-- **Genomic-Bottleneck Box Closure:** For any `0 ≤ B_init ≤ B_box`, `recombinedInnatePrior` lies
strictly inside the dynamical `invariant_box` `[-B_box, B_box]` for arbitrary parental alleles and
mutations. -/
theorem recombinedInnatePrior_mem_Icc
    (g1 g2 delta_mut t B_init B_box : ℝ)
    (hB0 : 0 ≤ B_init) (hB : B_init ≤ B_box) :
    -B_box ≤ recombinedInnatePrior g1 g2 delta_mut t B_init ∧
      recombinedInnatePrior g1 g2 delta_mut t B_init ≤ B_box := by
  unfold recombinedInnatePrior
  have hc := clipVal_mem_Icc (-B_init) B_init (t * g1 + (1 - t) * g2 + delta_mut) (by linarith)
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- **Precocial vs. Altricial Reversal Trade-Off:** An innate prior `w0 > 0` provides strictly
positive neonatal competence at `t = 0` in its ancestral contingency (`1 * w0 > 0 = 1 * 0`), but
under contingency reversal toward `-w_target < 0` at learning rate `η > 0`, requires strictly longer
reversal time `(w_target + w0) / η > w_target / η` than a zero-born altricial newborn. -/
theorem precocial_vs_altricial_reversal_tradeoff
    (w0 w_target η : ℝ) (hw0 : 0 < w0) (_hwt : 0 < w_target) (hη : 0 < η) :
    (1 : ℝ) * 0 < (1 : ℝ) * w0 ∧ w_target / η < (w_target + w0) / η := by
  refine ⟨by linarith, ?_⟩
  rw [add_div]
  have hpos : 0 < w0 / η := div_pos hw0 hη
  linarith

/-- Reversible transgenerational epigenetic mark update `clipVal (-1) 1 ((1/2) * epi + delta)`. -/
noncomputable def epigeneticImprintStep (epi delta : ℝ) : ℝ :=
  clipVal (-1) 1 ((1 / 2 : ℝ) * epi + delta)

/-- **Epigenetic Enclosure & Calm-Habitat Geometric Washout:** `epigeneticImprintStep` stays in
`[-1, 1]` for all `delta`, and in a calm generation (`delta = 0`) contracts strictly by `1/2`. -/
theorem epigeneticImprintStep_mem_Icc_and_contractive
    (epi delta : ℝ) (hepi : -1 ≤ epi ∧ epi ≤ 1) :
    (-1 ≤ epigeneticImprintStep epi delta ∧ epigeneticImprintStep epi delta ≤ 1) ∧
      |epigeneticImprintStep epi 0| = (1 / 2 : ℝ) * |epi| := by
  refine ⟨clipVal_mem_Icc (-1) 1 _ (by norm_num), ?_⟩
  unfold epigeneticImprintStep clipVal
  have hlo : -1 ≤ (1 / 2 : ℝ) * epi + 0 := by linarith [hepi.1]
  have hhi : (1 / 2 : ℝ) * epi + 0 ≤ 1 := by linarith [hepi.2]
  rw [max_eq_left hlo, min_eq_left hhi, add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-! ## 5. Conserved Endogenous Energetic Fission & Predator-Carrion Biomass Cycling -/

/-- **Conserved Energetic Fission Law:** When a sated parent (`b_repro ≤ b_parent ≤ 4`) spawns a
newborn via energetic split `0 < delta_b < b_repro`, both post-birth stocks lie strictly inside
`(0, 4)` and total metabolic energy `(b_parent - delta_b) + delta_b = b_parent` is conserved. -/
theorem energeticFission_bounds_and_conserved
    (b_parent b_repro delta_b : ℝ)
    (hd : 0 < delta_b) (hr : delta_b < b_repro) (hp : b_repro ≤ b_parent) (hmax : b_parent ≤ 4) :
    0 < b_parent - delta_b ∧ b_parent - delta_b < 4 ∧
      0 < delta_b ∧ delta_b < 4 ∧
      (b_parent - delta_b) + delta_b = b_parent := by
  refine ⟨by linarith, by linarith, hd, by linarith, by ring⟩

/-- **Conserved Trophic Strike & Carrion Deposition Law:** Routing somatic loss `0 ≤ loss_prey ≤ B_prey`
with trophic assimilation efficiency `η ∈ [0, 1]` into carnivore intake `η * loss_prey` and spatial
`carrion_grid` increment `(1 - η) * loss_prey` preserves non-negativity of all pools and exact
total biomass `B_next + intake + carrion_next = B_prey + carrion`. -/
theorem trophicStrike_and_carrion_conserved
    (B_prey carrion loss_prey η : ℝ)
    (_hBp : 0 ≤ B_prey) (hcar : 0 ≤ carrion)
    (hloss0 : 0 ≤ loss_prey) (hloss1 : loss_prey ≤ B_prey)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let B_next := B_prey - loss_prey
    let intake := η * loss_prey
    let carrion_next := carrion + (1 - η) * loss_prey
    0 ≤ B_next ∧ 0 ≤ intake ∧ 0 ≤ carrion_next ∧
      B_next + intake + carrion_next = B_prey + carrion := by
  intro B_next intake carrion_next
  have h1m : 0 ≤ 1 - η := by linarith
  have hint : 0 ≤ intake := mul_nonneg hη0 hloss0
  have hspill : 0 ≤ (1 - η) * loss_prey := mul_nonneg h1m hloss0
  refine ⟨by change 0 ≤ B_prey - loss_prey; linarith, hint, ?_, ?_⟩
  · change 0 ≤ carrion + (1 - η) * loss_prey
    linarith
  · change (B_prey - loss_prey) + η * loss_prey + (carrion + (1 - η) * loss_prey) = B_prey + carrion
    ring

end Physis.Developmental
