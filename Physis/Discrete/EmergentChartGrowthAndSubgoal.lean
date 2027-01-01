import Mathlib
import Arche.Core

/-!
# THEIA Emergent Exception-Chart Recruitment, Imprinted Barcode Shielding, Appetitive Subgoal Chaining & NREM Fluke Self-Pruning Laws (`TheiaEmergentChartGrowthAndSubgoalLaws`)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
of the five fixed-skull (`+0` appended coordinates, `0` post-birth CSR edits) emergent capability
growth laws (`ECG_01–ECG_05`) codified in `the discrete positive-cone modal specification` §5
and implemented in `physis_dynamics/emergent_chart_growth.py` and
`physis_dynamics/live_emergent_growth_upgrader.py`:

1. **`ECG_01` (`ECG_01_unrecruited_virgin_chart_zero_drag_and_single_slot_conflict_ignition_uniqueness`):**
   Unrecruited virgin exception-chart slots (`rec_cur = 0`) emit exact `0` readout (`0` active
   denominator drag, complementing `chartAtlas_dormantTerritory_exactZero_and_zeroDrag`), emit exact
   `0` ignition during novel un-myelinated exploration (`myel_c = 0`), ignite at most **one** virgin
   slot per conflict via daisy-chained `(rec_prev, myel_c, uloss_c)` coincidence (`ign_cur ≥ theta_ign`
   while `ign_next = 0`), and quench `< eps_quench` once an active child chart covers the exception
   (`child_m = z_cm`).
2. **`ECG_02` (`ECG_02_imprinted_barcode_separates_aliased_exception_and_locally_overrides_parent_without_erasure`):**
   An ignited exception slot with dynamically imprinted positive key `key_e` and anti-key `anti_a`
   remains `0` in the unaliased base context (`cr_par ≥ theta_par`), fires `match_c ≥ theta_ch` on
   the aliased exception context, rejects partial-overlap distractors carrying `a_feat`
   (`match_c < eps_anti`), and locally quenches the colliding parent readout (`cr_par < eps_quench`)
   while divisively shielding parent striatal habit erasure (`si_par < eps_shield`).
3. **`ECG_03` (`ECG_03_appetitive_chart_arrival_reafference_chains_zero_pay_subgoal_with_zero_retreat_or_stationary_farming`):**
   Pure positive-cone Appetitive Chart-Arrival Re-Afference (`(1, mr, [vnow_c, dv_c, dv_c])` shunted
   by `(0, mv, [vprev_c, vprev_c])` — the appetitive dual of `MMS_02`) ignites `≥ theta_sub` on
   `u_pay = 0` entry into a valued subgoal chart (`vnow = z_vn, vprev = 0, dv = z_dv`), evaluates to
   exact `0` when stationary (`dv = 0`) or entering an unvalued chart (`vnow = 0`), and quenches
   `< eps_ret` on `val → val` or retreat transitions (`vprev = z_vp`, eliminating closed-loop dither
   farming).
4. **`ECG_04` (`ECG_04_multi_sleep_inductive_backward_value_propagation_across_zero_breadcrumb_chain`):**
   Across an arbitrary `D`-step zero-breadcrumb (`u_pay = 0`) corridor `[0 → 1 → … → D]` where
   external reward anchors only goal `D`, `k` offline NREM 1-hop value-consolidation cycles satisfy
   `v^[k](i) = decide (i ≤ D ∧ D < i + k)` for all `k, i : ℕ`, lighting the entire chain `0..D` in
   `D + 1` sleep cycles.
5. **`ECG_05` (`ECG_05_nrem_self_pruning_recycles_unconsolidated_fluke_while_preserving_myelinated_chart_across_dawn`):**
   During NREM sleep (`nrem_c = z_nr`), any unconsolidated fluke recruitment (`rec_c = z_rc`,
   `myel_any = 0`) ignites `prune_c ≥ theta_pr` and recycles `rec_c < eps_clear` back to virgin
   reserve, whereas any consolidated exception chart (`myel_any = z_my`) quenches
   `prune_c < eps_shield` and holds `rec_c ≥ theta_hold` permanently across Dawn `rem_clear`.
-/

set_option autoImplicit false

namespace Physis.Discrete.EmergentChartGrowthAndSubgoal

open Real
open Arche.Core

private lemma shrinkTau_zero_at_origin {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private lemma shrinkTau_le_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact hy

private lemma shrinkTau_ge_of_add_le {tau out_lo y : ℝ}
    (hout : 0 < out_lo) (h : out_lo + tau ≤ y) :
    out_lo ≤ shrinkTau tau y := by
  unfold shrinkTau
  have hgt : tau < y := by linarith
  rw [if_pos hgt]
  linarith

private lemma nat_iterate_succ_apply {α : Type*} (f : α → α) (k : ℕ) (a : α) :
    Nat.iterate f (k + 1) a = f (Nat.iterate f k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change Nat.iterate f (k + 1) (f a) = f (Nat.iterate f k (f a))
    exact ih (f a)

/-- **`ECG_01`: Unrecruited Virgin Chart Zero-Drag & Daisy-Chain Single-Slot Conflict Ignition Uniqueness.** -/
theorem ECG_01_unrecruited_virgin_chart_zero_drag_and_single_slot_conflict_ignition_uniqueness
    {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau z_rp z_my z_ls z_cm theta_ign eps_quench : ℝ)
    (mi ms mr : ℕ)
    (ign_cur ign_next read_cur rec_prev rec_cur rec_next rec_shut child_m myel_c uloss_c feat_c key_c : Fin N)
    (u z_virgin z_nov z_conf z_cov : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hign_pos : 0 < theta_ign)
    (hrp : 0 ≤ z_rp) (hmy : 0 ≤ z_my) (hls : 0 ≤ z_ls) (hcm : 0 ≤ z_cm)
    (hG_ic : G.incoming ign_cur =
      [⟨TermSign.pos, mi, [rec_prev, myel_c, uloss_c]⟩,
       ⟨TermSign.zero, ms, [rec_cur, rec_cur]⟩,
       ⟨TermSign.zero, ms, [rec_shut, rec_shut]⟩,
       ⟨TermSign.zero, ms, [child_m, child_m]⟩])
    (hG_in : G.incoming ign_next =
      [⟨TermSign.pos, mi, [rec_cur, myel_c, uloss_c]⟩,
       ⟨TermSign.zero, ms, [rec_next, rec_next]⟩,
       ⟨TermSign.zero, ms, [rec_shut, rec_shut]⟩,
       ⟨TermSign.zero, ms, [child_m, child_m]⟩])
    (hG_rd : G.incoming read_cur =
      [⟨TermSign.pos, mr, [rec_cur, feat_c, key_c]⟩])
    (hu_ic : u ign_cur = 0) (hu_in : u ign_next = 0) (hu_rd : u read_cur = 0)
    (hzv_rc : z_virgin rec_cur = 0)
    (hzn_my : z_nov myel_c = 0)
    (hzc_rp : z_conf rec_prev = z_rp) (hzc_rc : z_conf rec_cur = 0)
    (hzc_sh : z_conf rec_shut = 0) (hzc_cm : z_conf child_m = 0)
    (hzc_my : z_conf myel_c = z_my) (hzc_ls : z_conf uloss_c = z_ls)
    (hzo_rp : z_cov rec_prev = z_rp) (hzo_rc : z_cov rec_cur = 0)
    (hzo_sh : z_cov rec_shut = 0) (hzo_cm : z_cov child_m = z_cm)
    (hzo_my : z_cov myel_c = z_my) (hzo_ls : z_cov uloss_c = z_ls)
    (hign_fire :
      theta_ign + tau ≤
        (g * ((mi : ℝ) * (z_rp * (z_my * z_ls)))) /
          (gL + g * ((mi : ℝ) * (z_rp * (z_my * z_ls)))))
    (hcov_quench :
      (g * ((mi : ℝ) * (z_rp * (z_my * z_ls)))) /
        (gL + g * ((mi : ℝ) * (z_rp * (z_my * z_ls)) + (ms : ℝ) * (z_cm * z_cm))) < eps_quench) :
    ol1Step g gL tau G u z_virgin read_cur = 0 ∧
      ol1Step g gL tau G u z_nov ign_cur = 0 ∧
      theta_ign ≤ ol1Step g gL tau G u z_conf ign_cur ∧
      ol1Step g gL tau G u z_conf ign_next = 0 ∧
      ol1Step g gL tau G u z_cov ign_cur < eps_quench := by
  have hprod : 0 ≤ z_rp * (z_my * z_ls) := mul_nonneg hrp (mul_nonneg hmy hls)
  have hcm2 : 0 ≤ z_cm * z_cm := mul_nonneg hcm hcm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum : G.signedSum z_virgin read_cur = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_rd]
      simp [TermSign.toReal, hzv_rc]
    have ht : ol1Target g gL G u z_virgin read_cur = 0 := by
      unfold ol1Target
      rw [hu_rd, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G.signedSum z_nov ign_cur = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_ic]
      simp [TermSign.toReal, hzn_my]
    have ht : ol1Target g gL G u z_nov ign_cur = 0 := by
      unfold ol1Target
      rw [hu_ic, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G.signedSum z_conf ign_cur = (mi : ℝ) * (z_rp * (z_my * z_ls)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_ic]
      simp [TermSign.toReal, hzc_rp, hzc_my, hzc_ls, hzc_rc, hzc_sh, hzc_cm]
    have hden : G.denomSum z_conf ign_cur = (mi : ℝ) * (z_rp * (z_my * z_ls)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_ic]
      simp [hzc_rp, hzc_my, hzc_ls, hzc_rc, hzc_sh, hzc_cm, abs_of_nonneg hprod]
    have ht :
        ol1Target g gL G u z_conf ign_cur =
          (g * ((mi : ℝ) * (z_rp * (z_my * z_ls)))) /
            (gL + g * ((mi : ℝ) * (z_rp * (z_my * z_ls)))) := by
      unfold ol1Target
      rw [hu_ic, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hign_pos hign_fire
  · have hsum : G.signedSum z_conf ign_next = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_in]
      simp [TermSign.toReal, hzc_rc]
    have ht : ol1Target g gL G u z_conf ign_next = 0 := by
      unfold ol1Target
      rw [hu_in, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G.signedSum z_cov ign_cur = (mi : ℝ) * (z_rp * (z_my * z_ls)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_ic]
      simp [TermSign.toReal, hzo_rp, hzo_my, hzo_ls, hzo_rc, hzo_sh, hzo_cm]
    have hden :
        G.denomSum z_cov ign_cur =
          (mi : ℝ) * (z_rp * (z_my * z_ls)) + (ms : ℝ) * (z_cm * z_cm) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_ic]
      simp [hzo_rp, hzo_my, hzo_ls, hzo_rc, hzo_sh, hzo_cm, abs_of_nonneg hprod, abs_of_nonneg hcm2]
    have ht :
        ol1Target g gL G u z_cov ign_cur =
          (g * ((mi : ℝ) * (z_rp * (z_my * z_ls)))) /
            (gL + g * ((mi : ℝ) * (z_rp * (z_my * z_ls)) + (ms : ℝ) * (z_cm * z_cm))) := by
      unfold ol1Target
      rw [hu_ic, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mi : ℝ) * (z_rp * (z_my * z_ls))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mi) hprod)
    have hden_pos :
        0 < gL + g * ((mi : ℝ) * (z_rp * (z_my * z_ls)) + (ms : ℝ) * (z_cm * z_cm)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mi) hprod)
            (mul_nonneg (Nat.cast_nonneg ms) hcm2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_cov ign_cur := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hcov_quench)

/-- **`ECG_02`: Imprinted Positive/Anti Visual Barcode Separates Aliased Exception & Locally Overrides Parent Without Erasure.** -/
theorem ECG_02_imprinted_barcode_separates_aliased_exception_and_locally_overrides_parent_without_erasure
    {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau z_rc z_ke z_e z_aa z_a z_p z_m z_ls z_el theta_ch theta_par eps_anti eps_quench eps_shield : ℝ)
    (mc ma mp mo me : ℕ)
    (match_c cr_par si_par rec_c key_e e_feat anti_a a_feat p_feat uloss_c elig_c : Fin N)
    (u z_base z_exc z_other z_ovr : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hch_pos : 0 < theta_ch) (hpar_pos : 0 < theta_par)
    (hrc : 0 ≤ z_rc) (hke : 0 ≤ z_ke) (he : 0 ≤ z_e) (haa : 0 ≤ z_aa) (ha : 0 ≤ z_a)
    (hp : 0 ≤ z_p) (hm : 0 ≤ z_m) (hls : 0 ≤ z_ls) (hel : 0 ≤ z_el)
    (hG_m : G.incoming match_c =
      [⟨TermSign.pos, mc, [rec_c, key_e, e_feat]⟩,
       ⟨TermSign.zero, ma, [anti_a, a_feat]⟩])
    (hG_cp : G.incoming cr_par =
      [⟨TermSign.pos, mp, [p_feat, p_feat]⟩,
       ⟨TermSign.zero, mo, [match_c, match_c]⟩])
    (hG_sp : G.incoming si_par =
      [⟨TermSign.pos, me, [uloss_c, elig_c, p_feat]⟩,
       ⟨TermSign.zero, mo, [match_c, match_c]⟩])
    (hu_m : u match_c = 0) (hu_cp : u cr_par = 0) (hu_sp : u si_par = 0)
    (hzb_e : z_base e_feat = 0)
    (hzb_p : z_base p_feat = z_p) (hzb_m : z_base match_c = 0)
    (hze_rc : z_exc rec_c = z_rc) (hze_ke : z_exc key_e = z_ke)
    (hze_e : z_exc e_feat = z_e) (hze_a : z_exc a_feat = 0)
    (hzo_rc : z_other rec_c = z_rc) (hzo_ke : z_other key_e = z_ke)
    (hzo_e : z_other e_feat = z_e) (hzo_aa : z_other anti_a = z_aa) (hzo_a : z_other a_feat = z_a)
    (hzv_p : z_ovr p_feat = z_p) (hzv_m : z_ovr match_c = z_m)
    (hzv_ls : z_ovr uloss_c = z_ls) (hzv_el : z_ovr elig_c = z_el)
    (hpar_fire :
      theta_par + tau ≤
        (g * ((mp : ℝ) * (z_p * z_p))) / (gL + g * ((mp : ℝ) * (z_p * z_p))))
    (hch_fire :
      theta_ch + tau ≤
        (g * ((mc : ℝ) * (z_rc * (z_ke * z_e)))) /
          (gL + g * ((mc : ℝ) * (z_rc * (z_ke * z_e)))))
    (hanti_rej :
      (g * ((mc : ℝ) * (z_rc * (z_ke * z_e)))) /
        (gL + g * ((mc : ℝ) * (z_rc * (z_ke * z_e)) + (ma : ℝ) * (z_aa * z_a))) < eps_anti)
    (hpar_quench :
      (g * ((mp : ℝ) * (z_p * z_p))) /
        (gL + g * ((mp : ℝ) * (z_p * z_p) + (mo : ℝ) * (z_m * z_m))) < eps_quench)
    (hsi_shield :
      (g * ((me : ℝ) * (z_ls * (z_el * z_p)))) /
        (gL + g * ((me : ℝ) * (z_ls * (z_el * z_p)) + (mo : ℝ) * (z_m * z_m))) < eps_shield) :
    ol1Step g gL tau G u z_base match_c = 0 ∧
      theta_par ≤ ol1Step g gL tau G u z_base cr_par ∧
      theta_ch ≤ ol1Step g gL tau G u z_exc match_c ∧
      ol1Step g gL tau G u z_other match_c < eps_anti ∧
      ol1Step g gL tau G u z_ovr cr_par < eps_quench ∧
      ol1Step g gL tau G u z_ovr si_par < eps_shield := by
  have hp2 : 0 ≤ z_p * z_p := mul_nonneg hp hp
  have hm2 : 0 ≤ z_m * z_m := mul_nonneg hm hm
  have hch_prod : 0 ≤ z_rc * (z_ke * z_e) := mul_nonneg hrc (mul_nonneg hke he)
  have hanti_prod : 0 ≤ z_aa * z_a := mul_nonneg haa ha
  have her_prod : 0 ≤ z_ls * (z_el * z_p) := mul_nonneg hls (mul_nonneg hel hp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : G.signedSum z_base match_c = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_m]
      simp [TermSign.toReal, hzb_e]
    have ht : ol1Target g gL G u z_base match_c = 0 := by
      unfold ol1Target
      rw [hu_m, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G.signedSum z_base cr_par = (mp : ℝ) * (z_p * z_p) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_cp]
      simp [TermSign.toReal, hzb_p, hzb_m]
    have hden : G.denomSum z_base cr_par = (mp : ℝ) * (z_p * z_p) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_cp]
      simp [hzb_p, hzb_m, abs_of_nonneg hp2]
    have ht :
        ol1Target g gL G u z_base cr_par =
          (g * ((mp : ℝ) * (z_p * z_p))) / (gL + g * ((mp : ℝ) * (z_p * z_p))) := by
      unfold ol1Target
      rw [hu_cp, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hpar_pos hpar_fire
  · have hsum : G.signedSum z_exc match_c = (mc : ℝ) * (z_rc * (z_ke * z_e)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_m]
      simp [TermSign.toReal, hze_rc, hze_ke, hze_e, hze_a]
    have hden : G.denomSum z_exc match_c = (mc : ℝ) * (z_rc * (z_ke * z_e)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_m]
      simp [hze_rc, hze_ke, hze_e, hze_a, abs_of_nonneg hch_prod]
    have ht :
        ol1Target g gL G u z_exc match_c =
          (g * ((mc : ℝ) * (z_rc * (z_ke * z_e)))) /
            (gL + g * ((mc : ℝ) * (z_rc * (z_ke * z_e)))) := by
      unfold ol1Target
      rw [hu_m, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hch_pos hch_fire
  · have hsum : G.signedSum z_other match_c = (mc : ℝ) * (z_rc * (z_ke * z_e)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_m]
      simp [TermSign.toReal, hzo_rc, hzo_ke, hzo_e, hzo_aa, hzo_a]
    have hden :
        G.denomSum z_other match_c =
          (mc : ℝ) * (z_rc * (z_ke * z_e)) + (ma : ℝ) * (z_aa * z_a) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_m]
      simp [hzo_rc, hzo_ke, hzo_e, hzo_aa, hzo_a, abs_of_nonneg hch_prod, abs_of_nonneg hanti_prod]
    have ht :
        ol1Target g gL G u z_other match_c =
          (g * ((mc : ℝ) * (z_rc * (z_ke * z_e)))) /
            (gL + g * ((mc : ℝ) * (z_rc * (z_ke * z_e)) + (ma : ℝ) * (z_aa * z_a))) := by
      unfold ol1Target
      rw [hu_m, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mc : ℝ) * (z_rc * (z_ke * z_e))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mc) hch_prod)
    have hden_pos :
        0 < gL + g * ((mc : ℝ) * (z_rc * (z_ke * z_e)) + (ma : ℝ) * (z_aa * z_a)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mc) hch_prod)
            (mul_nonneg (Nat.cast_nonneg ma) hanti_prod)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_other match_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hanti_rej)
  · have hsum : G.signedSum z_ovr cr_par = (mp : ℝ) * (z_p * z_p) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_cp]
      simp [TermSign.toReal, hzv_p, hzv_m]
    have hden :
        G.denomSum z_ovr cr_par =
          (mp : ℝ) * (z_p * z_p) + (mo : ℝ) * (z_m * z_m) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_cp]
      simp [hzv_p, hzv_m, abs_of_nonneg hp2, abs_of_nonneg hm2]
    have ht :
        ol1Target g gL G u z_ovr cr_par =
          (g * ((mp : ℝ) * (z_p * z_p))) /
            (gL + g * ((mp : ℝ) * (z_p * z_p) + (mo : ℝ) * (z_m * z_m))) := by
      unfold ol1Target
      rw [hu_cp, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mp : ℝ) * (z_p * z_p)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mp) hp2)
    have hden_pos :
        0 < gL + g * ((mp : ℝ) * (z_p * z_p) + (mo : ℝ) * (z_m * z_m)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mp) hp2)
            (mul_nonneg (Nat.cast_nonneg mo) hm2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_ovr cr_par := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hpar_quench)
  · have hsum : G.signedSum z_ovr si_par = (me : ℝ) * (z_ls * (z_el * z_p)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_sp]
      simp [TermSign.toReal, hzv_ls, hzv_el, hzv_p, hzv_m]
    have hden :
        G.denomSum z_ovr si_par =
          (me : ℝ) * (z_ls * (z_el * z_p)) + (mo : ℝ) * (z_m * z_m) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_sp]
      simp [hzv_ls, hzv_el, hzv_p, hzv_m, abs_of_nonneg her_prod, abs_of_nonneg hm2]
    have ht :
        ol1Target g gL G u z_ovr si_par =
          (g * ((me : ℝ) * (z_ls * (z_el * z_p)))) /
            (gL + g * ((me : ℝ) * (z_ls * (z_el * z_p)) + (mo : ℝ) * (z_m * z_m))) := by
      unfold ol1Target
      rw [hu_sp, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((me : ℝ) * (z_ls * (z_el * z_p))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg me) her_prod)
    have hden_pos :
        0 < gL + g * ((me : ℝ) * (z_ls * (z_el * z_p)) + (mo : ℝ) * (z_m * z_m)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg me) her_prod)
            (mul_nonneg (Nat.cast_nonneg mo) hm2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_ovr si_par := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hsi_shield)

/-- **`ECG_03`: Appetitive Chart-Arrival Re-Afference Chains `u_pay = 0` Subgoals With Zero Retreat or Stationary Farming.** -/
theorem ECG_03_appetitive_chart_arrival_reafference_chains_zero_pay_subgoal_with_zero_retreat_or_stationary_farming
    {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau z_vn z_dv z_vp theta_sub eps_ret : ℝ)
    (mr mv : ℕ) (r_sub vnow_c vprev_c dv_c : Fin N)
    (u z_arr z_stay z_zero z_ret : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hsub_pos : 0 < theta_sub)
    (hvn : 0 ≤ z_vn) (hdv : 0 ≤ z_dv) (hvp : 0 ≤ z_vp)
    (hG : G.incoming r_sub =
      [⟨TermSign.pos, mr, [vnow_c, dv_c, dv_c]⟩,
       ⟨TermSign.zero, mv, [vprev_c, vprev_c]⟩])
    (hu : u r_sub = 0)
    (hza_vn : z_arr vnow_c = z_vn) (hza_dv : z_arr dv_c = z_dv) (hza_vp : z_arr vprev_c = 0)
    (hzs_dv : z_stay dv_c = 0)
    (hzz_vn : z_zero vnow_c = 0)
    (hzr_vn : z_ret vnow_c = z_vn) (hzr_dv : z_ret dv_c = z_dv) (hzr_vp : z_ret vprev_c = z_vp)
    (hfire :
      theta_sub + tau ≤
        (g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)))) /
          (gL + g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)))))
    (hret :
      (g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)))) /
        (gL + g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)) + (mv : ℝ) * (z_vp * z_vp))) < eps_ret) :
    theta_sub ≤ ol1Step g gL tau G u z_arr r_sub ∧
      ol1Step g gL tau G u z_stay r_sub = 0 ∧
      ol1Step g gL tau G u z_zero r_sub = 0 ∧
      ol1Step g gL tau G u z_ret r_sub < eps_ret := by
  have hprod : 0 ≤ z_vn * (z_dv * z_dv) := mul_nonneg hvn (mul_nonneg hdv hdv)
  have hvp2 : 0 ≤ z_vp * z_vp := mul_nonneg hvp hvp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : G.signedSum z_arr r_sub = (mr : ℝ) * (z_vn * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hza_vn, hza_dv, hza_vp]
    have hden : G.denomSum z_arr r_sub = (mr : ℝ) * (z_vn * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hza_vn, hza_dv, hza_vp, abs_of_nonneg hprod]
    have ht :
        ol1Target g gL G u z_arr r_sub =
          (g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hsub_pos hfire
  · have hsum : G.signedSum z_stay r_sub = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzs_dv]
    have ht : ol1Target g gL G u z_stay r_sub = 0 := by
      unfold ol1Target
      rw [hu, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G.signedSum z_zero r_sub = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzz_vn]
    have ht : ol1Target g gL G u z_zero r_sub = 0 := by
      unfold ol1Target
      rw [hu, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G.signedSum z_ret r_sub = (mr : ℝ) * (z_vn * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzr_vn, hzr_dv, hzr_vp]
    have hden :
        G.denomSum z_ret r_sub =
          (mr : ℝ) * (z_vn * (z_dv * z_dv)) + (mv : ℝ) * (z_vp * z_vp) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzr_vn, hzr_dv, hzr_vp, abs_of_nonneg hprod, abs_of_nonneg hvp2]
    have ht :
        ol1Target g gL G u z_ret r_sub =
          (g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)) + (mv : ℝ) * (z_vp * z_vp))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mr : ℝ) * (z_vn * (z_dv * z_dv))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mr) hprod)
    have hden_pos :
        0 < gL + g * ((mr : ℝ) * (z_vn * (z_dv * z_dv)) + (mv : ℝ) * (z_vp * z_vp)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mr) hprod)
            (mul_nonneg (Nat.cast_nonneg mv) hvp2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_ret r_sub := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hret)

/-- **`ECG_04`: Multi-Sleep Inductive Backward Value Propagation Across a Zero-Breadcrumb Corridor.** -/
theorem ECG_04_multi_sleep_inductive_backward_value_propagation_across_zero_breadcrumb_chain
    (D : ℕ) :
    (∀ k i : ℕ,
      Nat.iterate
        (fun (v : ℕ → Bool) (j : ℕ) => decide (j = D) || (decide (j < D) && v (j + 1)))
        k (fun _ => false) i = decide (i ≤ D ∧ D < i + k)) ∧
    (∀ i : ℕ, i ≤ D →
      Nat.iterate
        (fun (v : ℕ → Bool) (j : ℕ) => decide (j = D) || (decide (j < D) && v (j + 1)))
        (D + 1) (fun _ => false) i = true) := by
  have hmain :
      ∀ k i : ℕ,
        Nat.iterate
          (fun (v : ℕ → Bool) (j : ℕ) => decide (j = D) || (decide (j < D) && v (j + 1)))
          k (fun _ => false) i = decide (i ≤ D ∧ D < i + k) := by
    intro k
    induction k with
    | zero =>
      intro i
      change false = decide (i ≤ D ∧ D < i + 0)
      symm
      rw [decide_eq_false_iff_not]
      omega
    | succ k ih =>
      intro i
      rw [nat_iterate_succ_apply]
      rw [ih (i + 1)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
  refine ⟨hmain, ?_⟩
  intro i hi
  rw [hmain (D + 1) i, decide_eq_true_iff]
  omega

/-- **`ECG_05`: NREM Self-Pruning Recycles Unconsolidated Flukes & Dawn Resets Episodic Phases While Preserving Myelinated Charts Across Dawn.** -/
theorem ECG_05_nrem_self_pruning_recycles_unconsolidated_fluke_while_preserving_myelinated_chart_across_dawn
    {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau z_nr z_rc z_my z_pr theta_pr theta_hold eps_shield eps_clear : ℝ)
    (mp mm m2 m3 mr : ℕ)
    (prune_c rec_c sub_ep nrem_c myel_any rem_clear : Fin N)
    (u z_fluke z_cons z_recycle z_dawn : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hpr_pos : 0 < theta_pr) (hhold_pos : 0 < theta_hold)
    (hnr : 0 ≤ z_nr) (hrc : 0 ≤ z_rc) (hmy : 0 ≤ z_my) (hpr : 0 ≤ z_pr)
    (hG_pr : G.incoming prune_c =
      [⟨TermSign.pos, mp, [nrem_c, rec_c]⟩,
       ⟨TermSign.zero, mm, [myel_any, myel_any]⟩])
    (hG_rc : G.incoming rec_c =
      [⟨TermSign.pos, m2, [rec_c, rec_c]⟩,
       ⟨TermSign.pos, m3, [rec_c, rec_c, rec_c]⟩,
       ⟨TermSign.zero, mr, [prune_c, prune_c]⟩])
    (hG_ep : G.incoming sub_ep =
      [⟨TermSign.pos, m2, [sub_ep, sub_ep]⟩,
       ⟨TermSign.pos, m3, [sub_ep, sub_ep, sub_ep]⟩,
       ⟨TermSign.zero, mr, [rem_clear, rem_clear]⟩])
    (hu_pr : u prune_c = 0) (hu_rc : u rec_c = 0) (hu_ep : u sub_ep = 0)
    (hzf_nr : z_fluke nrem_c = z_nr) (hzf_rc : z_fluke rec_c = z_rc) (hzf_my : z_fluke myel_any = 0)
    (hzc_nr : z_cons nrem_c = z_nr) (hzc_rc : z_cons rec_c = z_rc) (hzc_my : z_cons myel_any = z_my)
    (hzr_rc : z_recycle rec_c = z_rc) (hzr_pr : z_recycle prune_c = z_pr)
    (hzd_rc : z_dawn rec_c = z_rc) (hzd_pr : z_dawn prune_c = 0)
    (hzd_ep : z_dawn sub_ep = z_rc) (hzd_rm : z_dawn rem_clear = z_pr)
    (hpr_fire :
      theta_pr + tau ≤
        (g * ((mp : ℝ) * (z_nr * z_rc))) / (gL + g * ((mp : ℝ) * (z_nr * z_rc))))
    (hpr_shield :
      (g * ((mp : ℝ) * (z_nr * z_rc))) /
        (gL + g * ((mp : ℝ) * (z_nr * z_rc) + (mm : ℝ) * (z_my * z_my))) < eps_shield)
    (hrc_clear :
      (g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)))) /
        (gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr))) <
        eps_clear)
    (hrc_hold :
      theta_hold + tau ≤
        (g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)))) /
          (gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc))))) :
    theta_pr ≤ ol1Step g gL tau G u z_fluke prune_c ∧
      ol1Step g gL tau G u z_cons prune_c < eps_shield ∧
      ol1Step g gL tau G u z_recycle rec_c < eps_clear ∧
      ol1Step g gL tau G u z_dawn sub_ep < eps_clear ∧
      theta_hold ≤ ol1Step g gL tau G u z_dawn rec_c := by
  have hnr_rc : 0 ≤ z_nr * z_rc := mul_nonneg hnr hrc
  have hmy2 : 0 ≤ z_my * z_my := mul_nonneg hmy hmy
  have hrc2 : 0 ≤ z_rc * z_rc := mul_nonneg hrc hrc
  have hrc3 : 0 ≤ z_rc * (z_rc * z_rc) := mul_nonneg hrc hrc2
  have hpr2 : 0 ≤ z_pr * z_pr := mul_nonneg hpr hpr
  have hself_nn : 0 ≤ (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg m2) hrc2) (mul_nonneg (Nat.cast_nonneg m3) hrc3)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum : G.signedSum z_fluke prune_c = (mp : ℝ) * (z_nr * z_rc) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_pr]
      simp [TermSign.toReal, hzf_nr, hzf_rc, hzf_my]
    have hden : G.denomSum z_fluke prune_c = (mp : ℝ) * (z_nr * z_rc) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_pr]
      simp [hzf_nr, hzf_rc, hzf_my, abs_of_nonneg hnr_rc]
    have ht :
        ol1Target g gL G u z_fluke prune_c =
          (g * ((mp : ℝ) * (z_nr * z_rc))) / (gL + g * ((mp : ℝ) * (z_nr * z_rc))) := by
      unfold ol1Target
      rw [hu_pr, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hpr_pos hpr_fire
  · have hsum : G.signedSum z_cons prune_c = (mp : ℝ) * (z_nr * z_rc) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_pr]
      simp [TermSign.toReal, hzc_nr, hzc_rc, hzc_my]
    have hden :
        G.denomSum z_cons prune_c =
          (mp : ℝ) * (z_nr * z_rc) + (mm : ℝ) * (z_my * z_my) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_pr]
      simp [hzc_nr, hzc_rc, hzc_my, abs_of_nonneg hnr_rc, abs_of_nonneg hmy2]
    have ht :
        ol1Target g gL G u z_cons prune_c =
          (g * ((mp : ℝ) * (z_nr * z_rc))) /
            (gL + g * ((mp : ℝ) * (z_nr * z_rc) + (mm : ℝ) * (z_my * z_my))) := by
      unfold ol1Target
      rw [hu_pr, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mp : ℝ) * (z_nr * z_rc)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mp) hnr_rc)
    have hden_pos :
        0 < gL + g * ((mp : ℝ) * (z_nr * z_rc) + (mm : ℝ) * (z_my * z_my)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mp) hnr_rc)
            (mul_nonneg (Nat.cast_nonneg mm) hmy2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_cons prune_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hpr_shield)
  · have hsum :
        G.signedSum z_recycle rec_c =
          (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_rc]
      simp [TermSign.toReal, hzr_rc, hzr_pr]
    have hden :
        G.denomSum z_recycle rec_c =
          (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_rc]
      simp [hzr_rc, hzr_pr, abs_of_nonneg hrc2, abs_of_nonneg hrc3, abs_of_nonneg hpr2, add_assoc]
    have ht :
        ol1Target g gL G u z_recycle rec_c =
          (g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)))) /
            (gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr))) := by
      unfold ol1Target
      rw [hu_rc, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc))) :=
      mul_nonneg (le_of_lt hg) hself_nn
    have hden_pos :
        0 < gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg) (add_nonneg hself_nn (mul_nonneg (Nat.cast_nonneg mr) hpr2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_recycle rec_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hrc_clear)
  · have hsum :
        G.signedSum z_dawn sub_ep =
          (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_ep]
      simp [TermSign.toReal, hzd_ep, hzd_rm]
    have hden :
        G.denomSum z_dawn sub_ep =
          (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_ep]
      simp [hzd_ep, hzd_rm, abs_of_nonneg hrc2, abs_of_nonneg hrc3, abs_of_nonneg hpr2, add_assoc]
    have ht :
        ol1Target g gL G u z_dawn sub_ep =
          (g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)))) /
            (gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr))) := by
      unfold ol1Target
      rw [hu_ep, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc))) :=
      mul_nonneg (le_of_lt hg) hself_nn
    have hden_pos :
        0 < gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) + (mr : ℝ) * (z_pr * z_pr)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg) (add_nonneg hself_nn (mul_nonneg (Nat.cast_nonneg mr) hpr2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_dawn sub_ep := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hrc_clear)
  · have hsum :
        G.signedSum z_dawn rec_c =
          (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_rc]
      simp [TermSign.toReal, hzd_rc, hzd_pr]
    have hden :
        G.denomSum z_dawn rec_c =
          (m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_rc]
      simp [hzd_rc, hzd_pr, abs_of_nonneg hrc2, abs_of_nonneg hrc3]
    have ht :
        ol1Target g gL G u z_dawn rec_c =
          (g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)))) /
            (gL + g * ((m2 : ℝ) * (z_rc * z_rc) + (m3 : ℝ) * (z_rc * (z_rc * z_rc)))) := by
      unfold ol1Target
      rw [hu_rc, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hhold_pos hrc_hold

end Physis.Discrete.EmergentChartGrowthAndSubgoal
