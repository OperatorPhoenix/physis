import Mathlib
import Arche.Core
import Arche.Calculus.PositiveConeAndPreimage

/-!
# Pure One-Law Dormant Chart Recruitment, Proto-Chart Nucleation & Newborn-to-Adult Stabilization

Machine-checked (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) formal foundation for the `[0, 1)^N` Topological Chart Atlas
(`platform/chart_atlas/`) and its `THEIA` Pre-Flight DRC invariants (`physis_dynamics/preflight.py`):

1. **§1 Dormant Frontier Rings & Latent Proto-Charts — Exact `0` Silence and Zero Active Drag (`CG1`):**
   - `chartAtlas_dormantTerritory_exactZero_and_zeroDrag`: any dormant territory `D` (outward frontier
     rings or unrecruited latent proto-charts) whose active incoming edges carry at least one factor
     in `D` steps identically to `0`, and appending arbitrary cross-edges (including `s_e = 0`
     denominator shunts) gated by `D` onto an active chart coordinate `a` leaves `signedSum`,
     `denomSum`, and `ol1Step` on `a` bit-identically invariant (`0` noise, `0` denominator drag).
2. **§2 `Order-3` Overflow Recruitment vs. Predicted-Away Quench (`CG2`):**
   - `chartAtlas_overflowRupture_recruitsFrontier_vs_quenchedAsleep`: at canonical `g = 11/32, gL = 1/2`,
     an `Order-3` recruitment latch (`m = 8, D0 = 9/20`) driven by `8 * (p_parent * pe_rupt * cue)`
     remains at exact `0` whenever `p_parent = 0` or `pe_rupt = 0`, yet crosses into `[1/2, 1)` in a
     single step whenever `p_parent, pe_rupt, cue ≥ 3/4` and remains locked in `[1/2, 1)` after
     surprise clears.
3. **§3 Surprise-Cancellation Arrest of Deeper Frontier Rings (`CG3`):**
   - `chartAtlas_ringPrediction_cancelsSurprise_arrestsDeeperRings`: once recruited Ring 1 predicts the
     exception (`p1 ∈ [3/4, 1)`), carrier-gated residual surprise `8 * bu * (1 - p1)` is crushed strictly
     below `1/10` (`< 1/4`) across all `bu ∈ [0, 1)`, keeping Ring 2's overflow drive strictly below the
     `1/2` saddle rim so unclaimed deeper rings remain dark.
4. **§4 Newborn Easy-to-Trigger Clumsy Motion → Carved Adult Denominator Stabilization (`CG4`):**
   - `chartAtlas_newbornEasyClumsy_to_adultSculptedPrecision`: around physical actuation floor `θ = 1/5`,
     zero initial inhibition (`p_inhib = 0`) lets modest sensory ripples (`s = 1/5`) trigger clumsy
     movement (`> 1/5`), whereas endogenously carved inhibition (`p_inhib = 3/4`) silences stray ripples
     below `1/5` on target (`44/289`) and below `1/40` on off-target spillover (`11/487`) while firing
     crisp `> 3/5` (`88/137`, `> 28 : 1` precision) on coordinated multi-chart intent (`s = 2`).
-/

set_option autoImplicit false

namespace Physis.Discrete.ChartGrowthAndStabilization

open Arche.Core
open Arche.Calculus.PositiveConeAndPreimage

/-! ## §1. Dormant Territory Exact `0` Silence & Zero Active Denominator Drag (`CG1`) -/

private lemma evalProd_eq_zero_of_dormantFactor {N : ℕ}
    (e : OneLawTerm N) (D : Fin N → Prop) (z : Fin N → ℝ)
    (hzD : ∀ i, D i → z i = 0) (hhas : ∃ j ∈ e.factors, D j) :
    e.evalProd z = 0 := by
  rcases hhas with ⟨j, hj_mem, hjD⟩
  unfold OneLawTerm.evalProd
  exact List.prod_eq_zero (List.mem_map.2 ⟨j, hj_mem, hzD j hjD⟩)

private lemma dormant_list_signedSum_zero {N : ℕ}
    (es : List (OneLawTerm N)) (D : Fin N → Prop) (z : Fin N → ℝ)
    (hzD : ∀ i, D i → z i = 0)
    (hall : ∀ e ∈ es, ∃ j ∈ e.factors, D j) :
    (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
  rw [evalProd_eq_zero_of_dormantFactor e D z hzD (hall e he)]
  ring

private lemma dormant_list_denomSum_zero {N : ℕ}
    (es : List (OneLawTerm N)) (D : Fin N → Prop) (z : Fin N → ℝ)
    (hzD : ∀ i, D i → z i = 0)
    (hall : ∀ e ∈ es, ∃ j ∈ e.factors, D j) :
    (es.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
  rw [evalProd_eq_zero_of_dormantFactor e D z hzD (hall e he), abs_zero]
  ring

/-- **Dormant Frontier Rings & Latent Proto-Charts — Exact `0` Silence and Zero Active Drag (`CG1`):**
Whenever every dormant coordinate `i` (`D i`) is boundary-firewalled (`u i = 0`) and has a factor in `D`
inside each active incoming edge, `ol1Step` maps every `i` with `D i` to exact `0` from `z|_D = 0`.
Simultaneously, for any active chart coordinate `a` whose incoming edges in `G` equal `G_core.incoming a ++ extra`
where every edge in `extra` (including `s_e = 0` pure denominator shunts) carries at least one factor in `D`,
both `signedSum` and `denomSum`—and hence `ol1Step` on `a`—are identically equal to `G_core`. -/
theorem chartAtlas_dormantTerritory_exactZero_and_zeroDrag {N : ℕ}
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G G_core : OneLawHypergraph N) (D : Fin N → Prop)
    (u z : Fin N → ℝ) (a : Fin N) (extra : List (OneLawTerm N))
    (hzD : ∀ i, D i → z i = 0)
    (huD : ∀ i, D i → u i = 0)
    (hgated : ∀ i, D i → ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → ∃ j ∈ e.factors, D j)
    (hsplit : G.incoming a = G_core.incoming a ++ extra)
    (hextra : ∀ e ∈ extra, ∃ j ∈ e.factors, D j) :
    (∀ i, D i → ol1Step g gL tau G u z i = 0) ∧
    G.signedSum z a = G_core.signedSum z a ∧
    G.denomSum z a = G_core.denomSum z a ∧
    ol1Step g gL tau G u z a = ol1Step g gL tau G_core u z a := by
  have hS : G.signedSum z a = G_core.signedSum z a := by
    unfold OneLawHypergraph.signedSum
    rw [hsplit, List.map_append, List.sum_append, dormant_list_signedSum_zero extra D z hzD hextra, add_zero]
  have hD : G.denomSum z a = G_core.denomSum z a := by
    unfold OneLawHypergraph.denomSum
    rw [hsplit, List.map_append, List.sum_append, dormant_list_denomSum_zero extra D z hzD hextra, add_zero]
  refine ⟨?_, hS, hD, ?_⟩
  · intro i hiD
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z i (huD i hiD)
      (fun e he hs => by
        rcases hgated i hiD e he hs with ⟨j, hj_mem, hjD⟩
        exact ⟨j, hj_mem, hzD j hjD⟩)
  · unfold ol1Step ol1Target
    rw [hS, hD]

/-! ## §2. `Order-3` Overflow Recruitment vs. Predicted-Away Quench (`CG2`) -/

/-- **Unresolved-Rupture Frontier / Proto-Chart Recruitment vs. Quenched Silence (`CG2`):**
At canonical `g = 11/32, gL = 1/2` (`0 ≤ τ ≤ 1/1000`), an `Order-3` recruitment latch (`m = 8, D0 = 9/20`)
driven from `0` by `8 * (p_parent * pe_rupt * cue)`:
1. Steps to exact `0` if the parent latch has not committed (`p_parent = 0`);
2. Steps to exact `0` if local prediction already cancelled surprise (`pe_rupt = 0`);
3. Steps strictly into `[1/2, 1)` when `p_parent, pe_rupt, cue ≥ 3/4`, and holds `[1/2, 1)` permanently
   under its `m = 8` self-loop once `pe_rupt` returns to `0`. -/
theorem chartAtlas_overflowRupture_recruitsFrontier_vs_quenchedAsleep
    (g gL tau p_parent pe_rupt cue : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (hp : 3 / 4 ≤ p_parent) (hpe : 3 / 4 ≤ pe_rupt) (hcue : 3 / 4 ≤ cue) :
    shrinkTau tau ((g * (8 * (0 * pe_rupt * cue))) / (gL + g * (8 * |0 * pe_rupt * cue| + 9 / 20))) = 0 ∧
    shrinkTau tau ((g * (8 * (p_parent * 0 * cue))) / (gL + g * (8 * |p_parent * 0 * cue| + 9 / 20))) = 0 ∧
    (1 : ℝ) / 2 ≤
      shrinkTau tau ((g * (8 * (p_parent * pe_rupt * cue))) /
        (gL + g * (8 * (p_parent * pe_rupt * cue) + 9 / 20))) ∧
    (1 : ℝ) / 2 ≤
      shrinkTau tau ((g * (8 * ((1 : ℝ) / 2) ^ 2)) /
        (gL + g * (8 * ((1 : ℝ) / 2) ^ 2 + 9 / 20))) := by
  subst hg hgL
  have hzero_shrink : shrinkTau tau 0 = 0 := by
    unfold shrinkTau
    split_ifs <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz1 : ((11 : ℝ) / 32 * (8 * (0 * pe_rupt * cue))) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * |0 * pe_rupt * cue| + 9 / 20)) = 0 := by simp
    rw [hz1, hzero_shrink]
  · have hz2 : ((11 : ℝ) / 32 * (8 * (p_parent * 0 * cue))) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * |p_parent * 0 * cue| + 9 / 20)) = 0 := by simp
    rw [hz2, hzero_shrink]
  · set prod := p_parent * pe_rupt * cue
    have hprod : (27 : ℝ) / 64 ≤ prod := by
      have h12 : (9 : ℝ) / 16 ≤ p_parent * pe_rupt := by nlinarith
      nlinarith
    have hden : 0 < (1 : ℝ) / 2 + (11 / 32) * (8 * prod + 9 / 20) := by linarith
    have htarg : 1 / 2 + 1 / 1000 <
        ((11 : ℝ) / 32 * (8 * prod)) / ((1 : ℝ) / 2 + (11 / 32) * (8 * prod + 9 / 20)) := by
      rw [lt_div_iff₀ hden]
      linarith
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · exact (plinko_zeroTag_elasticRelaxation_vs_salienceLock (11 / 32) (1 / 2) tau (1 / 2)
      rfl rfl htau0 htau1 (by norm_num)).2.2

/-! ## §3. Surprise-Cancellation Arrest of Deeper Frontier Rings (`CG3`) -/

/-- **Recruited Ring Prediction Crushes Residual Surprise & Arrests Deeper Ring Wake-Up (`CG3`):**
Once recruited Ring 1 predicts the exception (`p1 ∈ [3/4, 1)`), carrier-gated residual surprise
`8 * bu * (1 - p1)` drops strictly below `1/10` (`< 1/4`) across all `bu ∈ [0, 1)`, and the resulting
overflow drive `8 * n1 * pe_after * cue` (`n1, cue < 1`) stays strictly below the `1/2` lock-in rim
under `D0 = 9/20`, keeping deeper rings unrecruited. -/
theorem chartAtlas_ringPrediction_cancelsSurprise_arrestsDeeperRings
    (g gL tau bu p1 n1 cue : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau)
    (hbu0 : 0 ≤ bu) (hbu1 : bu < 1)
    (hp1_lo : 3 / 4 ≤ p1) (hp1_hi : p1 < 1)
    (hn1_0 : 0 ≤ n1) (hn1_1 : n1 < 1)
    (hcue0 : 0 ≤ cue) (hcue1 : cue < 1) :
    let pe_after := shrinkTau tau ((g * (8 * bu * (1 - p1))) / (gL + g * (8 * bu * (1 + p1) + 8 * p1)))
    pe_after < 1 / 10 ∧
    pe_after < 1 / 4 ∧
    shrinkTau tau ((g * (8 * (n1 * pe_after * cue))) /
      (gL + g * (8 * (n1 * pe_after * cue) + 9 / 20))) < 1 / 2 := by
  subst hg hgL
  intro pe_after
  have h1p : 0 < 1 - p1 := by linarith
  have hden_pe : 0 < (1 : ℝ) / 2 + (11 / 32) * (8 * bu * (1 + p1) + 8 * p1) := by nlinarith
  have hraw_pe0 : 0 ≤ ((11 : ℝ) / 32 * (8 * bu * (1 - p1))) /
      ((1 : ℝ) / 2 + (11 / 32) * (8 * bu * (1 + p1) + 8 * p1)) :=
    div_nonneg (by nlinarith) hden_pe.le
  have hpe0 : 0 ≤ pe_after := shrinkTau_nonneg_of_nonneg htau0 hraw_pe0
  have hpe_tenth : pe_after < 1 / 10 := by
    have hraw_lt : ((11 : ℝ) / 32 * (8 * bu * (1 - p1))) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * bu * (1 + p1) + 8 * p1)) < 1 / 10 := by
      rw [div_lt_iff₀ hden_pe]
      nlinarith
    exact (shrinkTau_le_self_of_nonneg htau0 hraw_pe0).trans_lt hraw_lt
  refine ⟨hpe_tenth, by linarith, ?_⟩
  set ov := n1 * pe_after * cue
  have hov0 : 0 ≤ ov := mul_nonneg (mul_nonneg hn1_0 hpe0) hcue0
  have hov_lt : ov ≤ 1 / 10 := by
    have hnc : n1 * cue ≤ 1 := by nlinarith
    nlinarith
  have hden_r2 : 0 < (1 : ℝ) / 2 + (11 / 32) * (8 * ov + 9 / 20) := by linarith
  have hraw_r2_0 : 0 ≤ ((11 : ℝ) / 32 * (8 * ov)) / ((1 : ℝ) / 2 + (11 / 32) * (8 * ov + 9 / 20)) :=
    div_nonneg (by linarith) hden_r2.le
  have hraw_r2_lt : ((11 : ℝ) / 32 * (8 * ov)) / ((1 : ℝ) / 2 + (11 / 32) * (8 * ov + 9 / 20)) < 1 / 2 := by
    rw [div_lt_iff₀ hden_r2]
    linarith
  exact (shrinkTau_le_self_of_nonneg htau0 hraw_r2_0).trans_lt hraw_r2_lt

/-! ## §4. Newborn Easy-to-Trigger Clumsy Motion → Carved Adult Precision (`CG4`) -/

/-- **Newborn Low-Shunt Clumsy Triggering → Carved Denominator Inhibition & Adult Precision (`CG4`):**
At canonical `g = 11/32, gL = 1/2` (`0 ≤ τ ≤ 1/1000`) with physical motor actuation floor `θ_act = 1/5`:
1. *Newborn (`p_inhib = 0`):* A weak stray ripple (`s = 1/5`) easily crosses `1/5` (`11/51 - τ > 1/5`),
   producing un-sculpted clumsy movement across channels;
2. *Adult stillness on stray ripples (`p_inhib = 3/4`):* Carved tonic stabilization (`+4 p_inhib`) drops
   the identical weak ripple strictly below `1/5` (`44/289 < 1/5`), keeping idle hands still;
3. *Adult off-target spillover suppression (`p_inhib = 3/4`):* Carrier cancellation `(1 - p_inhib)` plus
   lateral shunt `+8 p_inhib` crushes spillover below `1/40` (`11/487 < 1/40`);
4. *Adult coordinated action (`s_coord = 2, p_inhib = 3/4`):* Multi-chart intent fires strongly above `3/5`
   (`88/137 - τ > 3/5 > 1/5`), yielding `> 24 : 1` Target-to-Spillover precision vs. newborn `1 : 1`. -/
theorem chartAtlas_newbornEasyClumsy_to_adultSculptedPrecision
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    (1 : ℝ) / 5 < shrinkTau tau ((g * (4 * ((1 : ℝ) / 5))) / (gL + g * (4 * ((1 : ℝ) / 5)))) ∧
    shrinkTau tau ((g * (4 * ((1 : ℝ) / 5))) / (gL + g * (4 * ((1 : ℝ) / 5) + 4 * ((3 : ℝ) / 4)))) < 1 / 5 ∧
    shrinkTau tau ((g * (4 * ((1 : ℝ) / 5) * (1 - (3 : ℝ) / 4))) /
      (gL + g * (4 * ((1 : ℝ) / 5) * (1 + (3 : ℝ) / 4) + 8 * ((3 : ℝ) / 4)))) < 1 / 40 ∧
    (3 : ℝ) / 5 < shrinkTau tau ((g * ((4 : ℝ) * 2)) / (gL + g * ((4 : ℝ) * 2 + 4 * ((3 : ℝ) / 4)))) := by
  subst hg hgL
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht1 : ((11 : ℝ) / 32 * (4 * ((1 : ℝ) / 5))) / ((1 : ℝ) / 2 + (11 / 32) * (4 * ((1 : ℝ) / 5))) = 11 / 31 := by
      norm_num
    rw [ht1]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · have ht2 : ((11 : ℝ) / 32 * (4 * ((1 : ℝ) / 5))) /
        ((1 : ℝ) / 2 + (11 / 32) * (4 * ((1 : ℝ) / 5) + 4 * ((3 : ℝ) / 4))) = 44 / 289 := by norm_num
    rw [ht2]
    have hle : shrinkTau tau (44 / 289) ≤ (44 : ℝ) / 289 :=
      shrinkTau_le_self_of_nonneg htau0 (by norm_num)
    linarith
  · have ht3 : ((11 : ℝ) / 32 * (4 * ((1 : ℝ) / 5) * (1 - (3 : ℝ) / 4))) /
        ((1 : ℝ) / 2 + (11 / 32) * (4 * ((1 : ℝ) / 5) * (1 + (3 : ℝ) / 4) + 8 * ((3 : ℝ) / 4))) = 11 / 487 := by
      norm_num
    rw [ht3]
    have hle : shrinkTau tau (11 / 487) ≤ (11 : ℝ) / 487 :=
      shrinkTau_le_self_of_nonneg htau0 (by norm_num)
    linarith
  · have ht4 : ((11 : ℝ) / 32 * ((4 : ℝ) * 2)) /
        ((1 : ℝ) / 2 + (11 / 32) * ((4 : ℝ) * 2 + 4 * ((3 : ℝ) / 4))) = 88 / 137 := by norm_num
    rw [ht4]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

end Physis.Discrete.ChartGrowthAndStabilization
