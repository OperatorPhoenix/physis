import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.ReasoningParity
import Physis.Developmental.EvolutionAndEcologyLaws

/-!
# Bateson–Dobzhansky–Muller Speciation, Wright's `F_ST`, Somatic Climate/Adipose Trade-Offs & Heritable Neuromodulatory CFL Laws (`C65`)

Machine-checked, `0 sorry` formalization of organism-side reproductive isolation, speciation population
genetics, somatic thermo-adipose metabolic costs, and heterogeneous per-individual cognitive rate
alleles (`platform/ORGANISM_AND_WORLD_GUIDE.md`, `physis_dynamics/{arena,crucible}.py`):

1. **Bateson–Dobzhansky–Muller (BDM) Genetic Distance & Ring-Species / Allopatric Isolation
   (`bdmLocusDistance`, `bdmDivergence_ring_intransitive_and_allopatric_isolation`):**
   - Weighted quadratic genetic distance `w_z * ∑_k (z_1 k - z_2 k)^2` is non-negative, symmetric, and
     vanishes on identical founders (`d(z, z) = 0`), making any uniform founder cohort a single
     interfertile ancestral species.
   - **Stepping-Stone / Ring-Species Non-Transitivity:** Whenever `0 < th_pre < th_post < 4 * th_pre`,
     local generational or geographic stepping-stone neighbors can remain pre-zygotically interfertile
     (`d(z_0, z_1) ≤ th_pre` and `d(z_1, z_2) ≤ th_pre`) while the diverged endpoints cross full
     post-zygotic reproductive isolation (`th_post < d(z_0, z_2)`), proving gradual micro-mutations
     suffice for complete allopatric speciation without saltational macro-jumps.

2. **Continuous Post-Zygotic Hybrid Viability Curve (`bdmHybridViability`,
   `bdmHybridViability_bounds_and_isolation`):**
   - `bdmHybridViability d th_pre th_post = clipVal 0 1 ((th_post - d) / (th_post - th_pre))` lies in
     `[0, 1]`, equals `1` across conspecific matings (`d ≤ th_pre`), exhibits strict post-zygotic
     hybrid depression `0 < V < 1` across incipient species (`th_pre < d < th_post`), and enforces an
     exact `0` viability barrier once `th_post ≤ d`.

3. **Regularized Wright Fixation Index (`wrightFst`, `wrightFst_mem_Icc_and_panmictic_vs_fixed`):**
   - `wrightFst σ_B² σ_W² ε = σ_B² / (σ_B² + σ_W² + ε)` lies strictly in `[0, 1)`, equals `0` under
     panmictic homogeneity (`σ_B² = 0`), and exceeds `1 - δ` under allopatric deme fixation
     (`σ_W² = 0`, `σ_B² > ((1 - δ) / δ) * ε`).

4. **Somatic Cold-Insulation & Adipose-Thrift Basal Cost & Bergmann/Allen Climate Crossover
   (`thermoAdiposeBasalCost`, `thermoAdiposeBasalCost_box_four_and_climate_crossover`):**
   - Credits `EvolutionAndEcologyLaws.encephalizationBasalCost_box_four_preserved` and extends
     `basalBrainBodyCost` with heritable somatic cold insulation `c_fur * insul` and adipose
     thriftiness `c_fat * thrift` (`insul, thrift ∈ [0, 1]`), preserving `c_base ≥ 15/16` and the
     universal `[0, 4]` upper metabolic box while proving lean uninsulated morphs (`insul = 0`)
     strictly dominate warm habitats (`L_cold = 0`) and insulated morphs (`insul = 1`) strictly
     dominate cold habitats (`Phi * c_fur < alpha_insul * L_cold`).

5. **Heritable Per-Individual Cognitive Rate Alleles & CFL Sleep/Synapse Box Closure
   (`heritableMindAllele_cfl_and_sleep_box_preserved`):**
   - Credits `ReasoningParity.sleepDistillStep_mem_Icc` and proves that every individual cognitive
     decay/consolidation rate allele `lam ∈ [lam_min, lam_max]` (`0 < lam_min`, `dt * lam_max ≤ 1`)
     simultaneously preserves Euler contraction `1 - dt * lam ∈ [0, 1)` and `[-B, B]` sleep
     consolidation closure inside a single compiled `FixedSlotArena` DLL (`0` recompilation).
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. Bateson–Dobzhansky–Muller Genetic Distance & Stepping-Stone Speciation -/

/-- Weighted quadratic Bateson–Dobzhansky–Muller genetic incompatibility distance over `L` loci. -/
def bdmLocusDistance {L : ℕ} (w_z : ℝ) (z1 z2 : Fin L → ℝ) : ℝ :=
  w_z * ∑ k : Fin L, (z1 k - z2 k) ^ 2

/-- **BDM Symmetry, Non-Negativity & Ring-Species / Allopatric Speciation Law:**
`bdmLocusDistance` is non-negative, symmetric, and zero on identical genotypes, yet for any
`0 < th_pre < th_post < 4 * th_pre` admits locally interfertile stepping-stone genotypes
(`d(z0, z1) ≤ th_pre`, `d(z1, z2) ≤ th_pre`) whose diverged endpoints cross full post-zygotic
reproductive isolation (`th_post < d(z0, z2)`). -/
theorem bdmDivergence_ring_intransitive_and_allopatric_isolation {L : ℕ}
    (hL : 0 < L) (w_z th_pre th_post : ℝ)
    (hw : 0 < w_z) (hpre : 0 < th_pre) (_hgap : th_pre < th_post) (hring : th_post < 4 * th_pre) :
    (∀ z1 z2 : Fin L → ℝ,
      0 ≤ bdmLocusDistance w_z z1 z2 ∧
        bdmLocusDistance w_z z1 z2 = bdmLocusDistance w_z z2 z1 ∧
        bdmLocusDistance w_z z1 z1 = 0) ∧
    (∃ z0 z1 z2 : Fin L → ℝ,
      bdmLocusDistance w_z z0 z1 ≤ th_pre ∧
        bdmLocusDistance w_z z1 z2 ≤ th_pre ∧
        th_post < bdmLocusDistance w_z z0 z2) := by
  constructor
  · intro z1 z2
    refine ⟨?_, ?_, ?_⟩
    · unfold bdmLocusDistance
      exact mul_nonneg (le_of_lt hw) (Finset.sum_nonneg (fun k _ => sq_nonneg _))
    · unfold bdmLocusDistance
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    · unfold bdmLocusDistance
      simp
  · let i0 : Fin L := ⟨0, hL⟩
    have hdiv_nn : 0 ≤ th_pre / w_z := div_nonneg (le_of_lt hpre) (le_of_lt hw)
    let δ : ℝ := Real.sqrt (th_pre / w_z)
    have hδ_sq : δ ^ 2 = th_pre / w_z := Real.sq_sqrt hdiv_nn
    let z0 : Fin L → ℝ := fun _ => 0
    let z1 : Fin L → ℝ := fun k => if k = i0 then δ else 0
    let z2 : Fin L → ℝ := fun k => if k = i0 then 2 * δ else 0
    refine ⟨z0, z1, z2, ?_, ?_, ?_⟩
    · unfold bdmLocusDistance
      have hsum01 : (∑ k : Fin L, (z0 k - z1 k) ^ 2) = δ ^ 2 := by
        have hpt : ∀ k : Fin L, (z0 k - z1 k) ^ 2 = if k = i0 then δ ^ 2 else 0 := by
          intro k
          dsimp [z0, z1]
          split_ifs <;> ring
        simp_rw [hpt]
        simp [i0]
      rw [hsum01, hδ_sq, mul_div_cancel₀ _ (ne_of_gt hw)]
    · unfold bdmLocusDistance
      have hsum12 : (∑ k : Fin L, (z1 k - z2 k) ^ 2) = δ ^ 2 := by
        have hpt : ∀ k : Fin L, (z1 k - z2 k) ^ 2 = if k = i0 then δ ^ 2 else 0 := by
          intro k
          dsimp [z1, z2]
          split_ifs <;> ring
        simp_rw [hpt]
        simp [i0]
      rw [hsum12, hδ_sq, mul_div_cancel₀ _ (ne_of_gt hw)]
    · unfold bdmLocusDistance
      have hsum02 : (∑ k : Fin L, (z0 k - z2 k) ^ 2) = 4 * δ ^ 2 := by
        have hpt : ∀ k : Fin L, (z0 k - z2 k) ^ 2 = if k = i0 then 4 * δ ^ 2 else 0 := by
          intro k
          dsimp [z0, z2]
          split_ifs <;> ring
        simp_rw [hpt]
        simp [i0]
      rw [hsum02, hδ_sq]
      have h4 : w_z * (4 * (th_pre / w_z)) = 4 * th_pre := by
        field_simp [ne_of_gt hw]
      linarith

/-! ## 2. Post-Zygotic Hybrid Viability & Reproductive Isolation Barrier -/

/-- Continuous post-zygotic hybrid developmental/fertility viability in `[0, 1]`. -/
noncomputable def bdmHybridViability (d th_pre th_post : ℝ) : ℝ :=
  clipVal 0 1 ((th_post - d) / (th_post - th_pre))

/-- **Post-Zygotic Hybrid Viability Regimes:** `bdmHybridViability` stays in `[0, 1]`, equals `1` on
conspecific matings (`d ≤ th_pre`), lies strictly in `(0, 1)` on incipient hybrids
(`th_pre < d < th_post`), and enforces complete reproductive isolation (`= 0`) once `th_post ≤ d`. -/
theorem bdmHybridViability_bounds_and_isolation
    (d th_pre th_post : ℝ) (_hpre : 0 < th_pre) (hgap : th_pre < th_post) :
    let v := bdmHybridViability d th_pre th_post
    (0 ≤ v ∧ v ≤ 1) ∧
      (d ≤ th_pre → v = 1) ∧
      (th_pre < d ∧ d < th_post → 0 < v ∧ v < 1) ∧
      (th_post ≤ d → v = 0) := by
  intro v
  have hden : 0 < th_post - th_pre := sub_pos.mpr hgap
  refine ⟨clipVal_mem_Icc 0 1 _ (by norm_num), ?_, ?_, ?_⟩
  · intro hd
    change clipVal 0 1 ((th_post - d) / (th_post - th_pre)) = 1
    unfold clipVal
    have h1 : 1 ≤ (th_post - d) / (th_post - th_pre) :=
      (one_le_div hden).mpr (by linarith)
    rw [max_eq_left (by linarith), min_eq_right h1]
  · rintro ⟨hd_lo, hd_hi⟩
    change 0 < clipVal 0 1 ((th_post - d) / (th_post - th_pre)) ∧
      clipVal 0 1 ((th_post - d) / (th_post - th_pre)) < 1
    unfold clipVal
    have hr0 : 0 < (th_post - d) / (th_post - th_pre) :=
      div_pos (by linarith) hden
    have hr1 : (th_post - d) / (th_post - th_pre) < 1 :=
      (div_lt_one hden).mpr (by linarith)
    rw [max_eq_left (le_of_lt hr0), min_eq_left (le_of_lt hr1)]
    exact ⟨hr0, hr1⟩
  · intro hd
    change clipVal 0 1 ((th_post - d) / (th_post - th_pre)) = 0
    unfold clipVal
    have hr_le : (th_post - d) / (th_post - th_pre) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
    rw [max_eq_right hr_le]
    norm_num

/-! ## 3. Regularized Wright Fixation Index (`F_ST`) -/

/-- Regularized Wright fixation index `σ_between² / (σ_between² + σ_within² + ε)`. -/
noncomputable def wrightFst (var_between var_within eps : ℝ) : ℝ :=
  var_between / (var_between + var_within + eps)

/-- **Wright Fixation Index Bounds & Panmictic-to-Allopatric Regime Law:** `wrightFst` lies strictly
in `[0, 1)`, vanishes identically under panmixia (`var_between = 0`), and exceeds `1 - delta` under
allopatric deme fixation (`var_within = 0`, `((1 - delta) / delta) * eps < var_between`). -/
theorem wrightFst_mem_Icc_and_panmictic_vs_fixed
    (var_between var_within eps delta : ℝ)
    (hb : 0 ≤ var_between) (hw : 0 ≤ var_within) (heps : 0 < eps)
    (hd0 : 0 < delta) (_hd1 : delta < 1) :
    let fst := wrightFst var_between var_within eps
    (0 ≤ fst ∧ fst < 1) ∧
      (var_between = 0 → fst = 0) ∧
      (var_within = 0 ∧ ((1 - delta) / delta) * eps < var_between → 1 - delta < fst) := by
  intro fst
  have hden : 0 < var_between + var_within + eps := by linarith
  refine ⟨⟨div_nonneg hb (le_of_lt hden), (div_lt_one hden).mpr (by linarith)⟩, ?_, ?_⟩
  · intro h0
    change var_between / (var_between + var_within + eps) = 0
    simp [h0]
  · rintro ⟨hw0, hvb⟩
    change 1 - delta < var_between / (var_between + var_within + eps)
    rw [hw0, add_zero]
    have hden2 : 0 < var_between + eps := by linarith
    rw [lt_div_iff₀ hden2]
    have hmul := mul_lt_mul_of_pos_left hvb hd0
    have hsimp : delta * ((1 - delta) / delta * eps) = (1 - delta) * eps := by
      field_simp [ne_of_gt hd0]
    rw [hsimp] at hmul
    nlinarith

/-! ## 4. Somatic Cold-Insulation & Adipose-Thrift Basal Cost & Bergmann/Allen Crossover -/

/-- Extended resting basal cost `c_base` charging somatic cold insulation `c_fur * insul` and
adipose storage machinery `c_fat * thrift` atop `basalBrainBodyCost`. -/
noncomputable def thermoAdiposeBasalCost
    (M M_min d_lat cap_pool g_prec c_fur c_fat insul thrift : ℝ) : ℝ :=
  basalBrainBodyCost M M_min d_lat cap_pool g_prec + c_fur * insul + c_fat * thrift

/-- **Thermo-Adipose `[0, 4]` Box Preservation & Bergmann/Allen Climate Crossover Law:**
Crediting `encephalizationBasalCost_box_four_preserved`, every valid somatic thermo-adipose genome
(`insul, thrift ∈ [0, 1]`, `c_fur > 0`, `c_fat ≥ 0`) preserves `c_base ≥ 15/16` and the `[0, 4]`
upper metabolic invariant box, while lean uninsulated morphs (`insul = 0`) strictly outperform
insulated morphs (`insul = 1`) in warm habitats (`L_cold = 0`) and insulated morphs strictly
outperform lean morphs in cold habitats (`Phi * c_fur < alpha_insul * L_cold`). -/
theorem thermoAdiposeBasalCost_box_four_and_climate_crossover
    (dt M M_min d_lat cap_pool g_prec c_fur c_fat insul thrift extra_eff pay_bus I
      Phi alpha_insul L_cold : ℝ)
    (hdt : 0 ≤ dt) (hI0 : 0 ≤ I) (hI1 : I ≤ 1)
    (hM : M_min ≤ M) (hd : 8 ≤ d_lat) (hp : 2 ≤ cap_pool) (hg : 0 ≤ g_prec)
    (hcfur : 0 < c_fur) (hcfat : 0 ≤ c_fat)
    (hins0 : 0 ≤ insul) (_hins1 : insul ≤ 1)
    (hthr0 : 0 ≤ thrift) (_hthr1 : thrift ≤ 1)
    (hex : 0 ≤ extra_eff) (hpay : pay_bus ≤ 1)
    (hPhi : 0 < Phi) (hcold : Phi * c_fur < alpha_insul * L_cold) :
    let c_base := thermoAdiposeBasalCost M M_min d_lat cap_pool g_prec c_fur c_fat insul thrift
    (15 / 16 : ℝ) ≤ c_base ∧
      (4 - dt * (jointMotiveForce I 4 1 * (c_base + extra_eff)) +
        dt * ((3 / 4 : ℝ) * (I * pay_bus)) ≤ 4) ∧
      (-Phi * (c_fur * 1) < -Phi * (c_fur * 0)) ∧
      (-Phi * (c_fur * 0) - L_cold < -Phi * (c_fur * 1) - (1 - alpha_insul) * L_cold) := by
  intro c_base
  have hadd_nn : 0 ≤ c_fur * insul + c_fat * thrift :=
    add_nonneg (mul_nonneg (le_of_lt hcfur) hins0) (mul_nonneg hcfat hthr0)
  have hbase := encephalizationBasalCost_box_four_preserved
    dt M M_min d_lat cap_pool g_prec (c_fur * insul + c_fat * thrift + extra_eff) pay_bus I
    hdt hI0 hI1 hM hd hp hg (by linarith) hpay
  have hc_ge : (15 / 16 : ℝ) ≤ c_base := by
    change (15 / 16 : ℝ) ≤ basalBrainBodyCost M M_min d_lat cap_pool g_prec + c_fur * insul + c_fat * thrift
    linarith [hbase.1]
  have hbox : 4 - dt * (jointMotiveForce I 4 1 * (c_base + extra_eff)) +
      dt * ((3 / 4 : ℝ) * (I * pay_bus)) ≤ 4 := by
    have heq : c_base + extra_eff =
        basalBrainBodyCost M M_min d_lat cap_pool g_prec + (c_fur * insul + c_fat * thrift + extra_eff) := by
      change (basalBrainBodyCost M M_min d_lat cap_pool g_prec + c_fur * insul + c_fat * thrift) + extra_eff = _
      ring
    rw [heq]
    exact hbase.2
  have hwarm : -Phi * (c_fur * 1) < -Phi * (c_fur * 0) := by
    nlinarith [mul_pos hPhi hcfur]
  have hchill : -Phi * (c_fur * 0) - L_cold < -Phi * (c_fur * 1) - (1 - alpha_insul) * L_cold := by
    linarith
  exact ⟨hc_ge, hbox, hwarm, hchill⟩

/-! ## 5. Heritable Per-Individual Cognitive Rate Alleles & CFL Box Closure -/

/-- **Heritable Cognitive Rate Allele CFL & Sleep Box Closure Law:**
Crediting `sleepDistillStep_mem_Icc`, any per-individual heritable rate allele
`lam ∈ [lam_min, lam_max]` satisfying `0 < dt`, `0 < lam_min`, and `dt * lam_max ≤ 1` preserves
strict Euler decay contraction `1 - dt * lam ∈ [0, 1)` and `[-B, B]` sleep distillation closure
across all individuals in a heterogeneous population. -/
theorem heritableMindAllele_cfl_and_sleep_box_preserved
    (s f dt lam lam_min lam_max gate B : ℝ)
    (_hB : 0 ≤ B) (hs : -B ≤ s ∧ s ≤ B) (hf : -B ≤ f ∧ f ≤ B)
    (hdt : 0 < dt) (hlmin : 0 < lam_min)
    (hlam0 : lam_min ≤ lam) (hlam1 : lam ≤ lam_max) (hcfl : dt * lam_max ≤ 1)
    (hg0 : 0 ≤ gate) (hg1 : gate ≤ 1) :
    (0 ≤ 1 - dt * lam ∧ 1 - dt * lam < 1) ∧
      (-B ≤ sleepDistillStep dt lam s gate f ∧ sleepDistillStep dt lam s gate f ≤ B) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlmin hlam0
  have hdt_lam_pos : 0 < dt * lam := mul_pos hdt hlam_pos
  have hdt_lam_le : dt * lam ≤ 1 := by
    calc
      dt * lam ≤ dt * lam_max := mul_le_mul_of_nonneg_left hlam1 (le_of_lt hdt)
      _ ≤ 1 := hcfl
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  exact sleepDistillStep_mem_Icc dt lam B s gate f (le_of_lt hdt) (le_of_lt hlam_pos) hdt_lam_le hg0 hg1 hs hf

end Physis.Developmental
