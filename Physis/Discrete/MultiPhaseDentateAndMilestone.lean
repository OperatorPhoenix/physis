import Mathlib
import Arche.Core

/-!
# THEIA Multi-Phase `Order-2` Dentate-Gyrus, Synchronized Milestone-Veto Operant Pipe & Non-Wrapping Chapter Chain Laws (`TheiaMultiPhaseDentateAndMilestoneLaws`)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
of the four multi-milestone chapter progression laws backing `physis_dynamics/live_chapter_diagnostic.py`
(`MPD_01–MPD_04`):

1. **`MPD_01` (`MPD_01_zero_hop_pay_bleeds_across_milestone_vs_vetoed_delay_stage_zero_bleed`):**
   An unvetoed `0`-hop `u_pay` striatal write gate ignites `≥ theta_ign` at substep `0` of a milestone
   reward pulse before delayed milestone detection arrives (stamping pre-milestone button eligibility
   onto newly entered post-milestone rooms), whereas a synchronized milestone-vetoed operant delay
   stage `pop_c` stays strictly `< theta_quench`.
2. **`MPD_02` (`MPD_02_unshunted_phase0_dentate_read_bleeds_into_phase1_vs_phase_gated_dentate_isolation`):**
   Without direct `sub_1` shunting on `ctx_read_p0`, Phase-0 Dentate-Gyrus readouts bleed `≥ theta_bleed`
   into Phase 1 whenever `p1_override = 0`, whereas direct `sub_1` shunting crushes `ctx_read_p0 < eps_quench`
   while a Phase-1 `Order-2` Dentate-Gyrus pair `dg1_c` fires `≥ theta_pair` on full pair coincidence
   and evaluates to exact `0` on partial single-column overlap (`z_miss c2_c = 0`).
3. **`MPD_03` (`MPD_03_mod3_milestone_ring_wraps_to_phase0_on_third_milestone_vs_monotone_shift_retention`):**
   A `Mod-3` milestone ring (`trig_0` shunting `sub_2`) collapses `sub_2 < theta_sep` on Milestone #3
   (wrapping the organism back onto Phase-0 pre-Parcel habits), whereas a monotone shift latch retains
   `sub_2 ≥ theta_sep`.
4. **`MPD_04` (`MPD_04_learned_habit_peer_shunt_suppresses_innate_cortical_babble_while_preserving_novel_exploration`):**
   Peer `go_btn_pool` shunting on `prop_c` preserves innate cortical exploration `≥ theta_babble` on
   novel screens (`gp_peer = 0`) while suppressing `prop_c < theta_quench` once a peer action has a
   consolidated habit (`gp_peer = z_gp`).
-/

namespace Physis.Discrete.MultiPhaseDentateAndMilestone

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

/-- **`MPD_01`: Zero-Hop `u_pay` Bleeds Across Milestone vs. Vetoed Operant Delay Stage Zero Bleed.** -/
theorem MPD_01_zero_hop_pay_bleeds_across_milestone_vs_vetoed_delay_stage_zero_bleed
    {N : ℕ} (G_raw G_veto : OneLawHypergraph N)
    (g gL tau z_pay z_el z_pre z_pd z_ms theta_ign theta_quench : ℝ)
    (m_w m_d m_v : ℕ) (pay_c el_c pre_c sal_c pd_c ms_c pop_c : Fin N)
    (u z_t0 z_vt : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hign_pos : 0 < theta_ign)
    (hpay : 0 ≤ z_pay) (hel : 0 ≤ z_el) (hpre : 0 ≤ z_pre)
    (hpd : 0 ≤ z_pd) (hms : 0 ≤ z_ms)
    (hGraw : G_raw.incoming sal_c = [⟨TermSign.pos, m_w, [pay_c, el_c, pre_c]⟩])
    (hGveto : G_veto.incoming pop_c =
      [⟨TermSign.pos, m_d, [pd_c, pd_c, pd_c]⟩, ⟨TermSign.zero, m_v, [ms_c, ms_c]⟩])
    (hu_sal : u sal_c = 0) (hu_pop : u pop_c = 0)
    (hz0_p : z_t0 pay_c = z_pay) (hz0_e : z_t0 el_c = z_el) (hz0_pr : z_t0 pre_c = z_pre)
    (hzv_pd : z_vt pd_c = z_pd) (hzv_ms : z_vt ms_c = z_ms)
    (hbleed :
      theta_ign + tau ≤
        (g * ((m_w : ℝ) * (z_pay * (z_el * z_pre)))) /
          (gL + g * ((m_w : ℝ) * (z_pay * (z_el * z_pre)))))
    (hquench :
      (g * ((m_d : ℝ) * (z_pd * (z_pd * z_pd)))) /
        (gL + g * ((m_d : ℝ) * (z_pd * (z_pd * z_pd)) + (m_v : ℝ) * (z_ms * z_ms))) < theta_quench) :
    theta_ign ≤ ol1Step g gL tau G_raw u z_t0 sal_c ∧
      ol1Step g gL tau G_veto u z_vt pop_c < theta_quench := by
  refine ⟨?_, ?_⟩
  · have hpr3 : 0 ≤ z_pay * (z_el * z_pre) := mul_nonneg hpay (mul_nonneg hel hpre)
    have hsum : G_raw.signedSum z_t0 sal_c = (m_w : ℝ) * (z_pay * (z_el * z_pre)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGraw]
      simp [TermSign.toReal, hz0_p, hz0_e, hz0_pr]
    have hden : G_raw.denomSum z_t0 sal_c = (m_w : ℝ) * (z_pay * (z_el * z_pre)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGraw]
      simp [hz0_p, hz0_e, hz0_pr, abs_of_nonneg hpr3]
    have ht :
        ol1Target g gL G_raw u z_t0 sal_c =
          (g * ((m_w : ℝ) * (z_pay * (z_el * z_pre)))) /
            (gL + g * ((m_w : ℝ) * (z_pay * (z_el * z_pre)))) := by
      unfold ol1Target
      rw [hu_sal, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hign_pos hbleed
  · have hpd3 : 0 ≤ z_pd * (z_pd * z_pd) := mul_nonneg hpd (mul_nonneg hpd hpd)
    have hms2 : 0 ≤ z_ms * z_ms := mul_nonneg hms hms
    have hsum_v : G_veto.signedSum z_vt pop_c = (m_d : ℝ) * (z_pd * (z_pd * z_pd)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGveto]
      simp [TermSign.toReal, hzv_pd]
    have hden_v :
        G_veto.denomSum z_vt pop_c =
          (m_d : ℝ) * (z_pd * (z_pd * z_pd)) + (m_v : ℝ) * (z_ms * z_ms) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGveto]
      simp [hzv_pd, hzv_ms, abs_of_nonneg hpd3, abs_of_nonneg hms2]
    have ht_v :
        ol1Target g gL G_veto u z_vt pop_c =
          (g * ((m_d : ℝ) * (z_pd * (z_pd * z_pd)))) /
            (gL + g * ((m_d : ℝ) * (z_pd * (z_pd * z_pd)) + (m_v : ℝ) * (z_ms * z_ms))) := by
      unfold ol1Target
      rw [hu_pop, hsum_v, hden_v]
      simp
    have hnum_nn : 0 ≤ g * ((m_d : ℝ) * (z_pd * (z_pd * z_pd))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m_d) hpd3)
    have hden_pos :
        0 < gL + g * ((m_d : ℝ) * (z_pd * (z_pd * z_pd)) + (m_v : ℝ) * (z_ms * z_ms)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m_d) hpd3)
            (mul_nonneg (Nat.cast_nonneg m_v) hms2)))
    have hy_nn : 0 ≤ ol1Target g gL G_veto u z_vt pop_c := by
      rw [ht_v]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht_v]; exact hquench)

/-- **`MPD_02`: Unshunted Phase-0 Dentate Read Bleeds Into Phase 1 vs. Phase-Gated Dentate Isolation.** -/
theorem MPD_02_unshunted_phase0_dentate_read_bleeds_into_phase1_vs_phase_gated_dentate_isolation
    {N : ℕ} (G_bleed G_iso : OneLawHypergraph N)
    (g gL tau z_eo z_sub z_c1 z_c2 theta_bleed eps_quench theta_pair : ℝ)
    (m_dr m_sh m_dg : ℕ) (eo_c ov_c sub_c cr0_c c1_c c2_c dg1_c : Fin N)
    (u z_p1 z_miss : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hbleed_pos : 0 < theta_bleed) (hpair_pos : 0 < theta_pair)
    (heo : 0 ≤ z_eo) (hsub : 0 ≤ z_sub) (hc1 : 0 ≤ z_c1) (hc2 : 0 ≤ z_c2)
    (hGb : G_bleed.incoming cr0_c =
      [⟨TermSign.pos, m_dr, [eo_c]⟩, ⟨TermSign.zero, m_sh, [ov_c]⟩])
    (hGi_cr : G_iso.incoming cr0_c =
      [⟨TermSign.pos, m_dr, [eo_c]⟩, ⟨TermSign.zero, m_sh, [sub_c, sub_c]⟩])
    (hGi_dg : G_iso.incoming dg1_c = [⟨TermSign.pos, m_dg, [c1_c, c2_c]⟩])
    (hu_cr : u cr0_c = 0) (hu_dg : u dg1_c = 0)
    (hz_eo : z_p1 eo_c = z_eo) (hz_ov : z_p1 ov_c = 0) (hz_sub : z_p1 sub_c = z_sub)
    (hz_c1 : z_p1 c1_c = z_c1) (hz_c2 : z_p1 c2_c = z_c2)
    (hzm_c2 : z_miss c2_c = 0)
    (hcr_bleed :
      theta_bleed + tau ≤ (g * ((m_dr : ℝ) * z_eo)) / (gL + g * ((m_dr : ℝ) * z_eo)))
    (hcr_quench :
      (g * ((m_dr : ℝ) * z_eo)) /
        (gL + g * ((m_dr : ℝ) * z_eo + (m_sh : ℝ) * (z_sub * z_sub))) < eps_quench)
    (hdg_fire :
      theta_pair + tau ≤
        (g * ((m_dg : ℝ) * (z_c1 * z_c2))) / (gL + g * ((m_dg : ℝ) * (z_c1 * z_c2)))) :
    theta_bleed ≤ ol1Step g gL tau G_bleed u z_p1 cr0_c ∧
      ol1Step g gL tau G_iso u z_p1 cr0_c < eps_quench ∧
      theta_pair ≤ ol1Step g gL tau G_iso u z_p1 dg1_c ∧
      ol1Step g gL tau G_iso u z_miss dg1_c = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : G_bleed.signedSum z_p1 cr0_c = (m_dr : ℝ) * z_eo := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGb]
      simp [TermSign.toReal, hz_eo]
    have hden : G_bleed.denomSum z_p1 cr0_c = (m_dr : ℝ) * z_eo := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGb]
      simp [hz_eo, hz_ov, abs_of_nonneg heo]
    have ht :
        ol1Target g gL G_bleed u z_p1 cr0_c =
          (g * ((m_dr : ℝ) * z_eo)) / (gL + g * ((m_dr : ℝ) * z_eo)) := by
      unfold ol1Target
      rw [hu_cr, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hbleed_pos hcr_bleed
  · have hsub2 : 0 ≤ z_sub * z_sub := mul_nonneg hsub hsub
    have hsum_i : G_iso.signedSum z_p1 cr0_c = (m_dr : ℝ) * z_eo := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGi_cr]
      simp [TermSign.toReal, hz_eo]
    have hden_i :
        G_iso.denomSum z_p1 cr0_c = (m_dr : ℝ) * z_eo + (m_sh : ℝ) * (z_sub * z_sub) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGi_cr]
      simp [hz_eo, hz_sub, abs_of_nonneg heo, abs_of_nonneg hsub2]
    have ht_i :
        ol1Target g gL G_iso u z_p1 cr0_c =
          (g * ((m_dr : ℝ) * z_eo)) /
            (gL + g * ((m_dr : ℝ) * z_eo + (m_sh : ℝ) * (z_sub * z_sub))) := by
      unfold ol1Target
      rw [hu_cr, hsum_i, hden_i]
      simp
    have hnum_nn : 0 ≤ g * ((m_dr : ℝ) * z_eo) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m_dr) heo)
    have hden_pos : 0 < gL + g * ((m_dr : ℝ) * z_eo + (m_sh : ℝ) * (z_sub * z_sub)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m_dr) heo)
            (mul_nonneg (Nat.cast_nonneg m_sh) hsub2)))
    have hy_nn : 0 ≤ ol1Target g gL G_iso u z_p1 cr0_c := by
      rw [ht_i]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht_i]; exact hcr_quench)
  · have hc12 : 0 ≤ z_c1 * z_c2 := mul_nonneg hc1 hc2
    have hsum_d : G_iso.signedSum z_p1 dg1_c = (m_dg : ℝ) * (z_c1 * z_c2) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGi_dg]
      simp [TermSign.toReal, hz_c1, hz_c2]
    have hden_d : G_iso.denomSum z_p1 dg1_c = (m_dg : ℝ) * (z_c1 * z_c2) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGi_dg]
      simp [hz_c1, hz_c2, abs_of_nonneg hc12]
    have ht_d :
        ol1Target g gL G_iso u z_p1 dg1_c =
          (g * ((m_dg : ℝ) * (z_c1 * z_c2))) / (gL + g * ((m_dg : ℝ) * (z_c1 * z_c2))) := by
      unfold ol1Target
      rw [hu_dg, hsum_d, hden_d]
      simp
    unfold ol1Step
    rw [ht_d]
    exact shrinkTau_ge_of_add_le hpair_pos hdg_fire
  · have hsum_m : G_iso.signedSum z_miss dg1_c = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGi_dg]
      simp [TermSign.toReal, hzm_c2]
    have ht_m : ol1Target g gL G_iso u z_miss dg1_c = 0 := by
      unfold ol1Target
      rw [hu_dg, hsum_m]
      simp
    unfold ol1Step
    rw [ht_m]
    exact shrinkTau_zero_at_origin htau

/-- **`MPD_03`: `Mod-3` Milestone Ring Wraps to Phase 0 on Third Milestone vs. Monotone Shift Retention.** -/
theorem MPD_03_mod3_milestone_ring_wraps_to_phase0_on_third_milestone_vs_monotone_shift_retention
    {N : ℕ} (G_ring G_mono : OneLawHypergraph N)
    (g gL tau z_s2 z_t0 theta_sep : ℝ)
    (m_hold m_wrap : ℕ) (sub2_c trig0_c : Fin N)
    (u z_ms3 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hsep : 0 < theta_sep)
    (hs2 : 0 ≤ z_s2) (ht0 : 0 ≤ z_t0)
    (hGr : G_ring.incoming sub2_c =
      [⟨TermSign.pos, m_hold, [sub2_c, sub2_c]⟩, ⟨TermSign.zero, m_wrap, [trig0_c, trig0_c]⟩])
    (hGm : G_mono.incoming sub2_c = [⟨TermSign.pos, m_hold, [sub2_c, sub2_c]⟩])
    (hu : u sub2_c = 0)
    (hz_s2 : z_ms3 sub2_c = z_s2) (hz_t0 : z_ms3 trig0_c = z_t0)
    (hwrap_lt :
      (g * ((m_hold : ℝ) * (z_s2 * z_s2))) /
        (gL + g * ((m_hold : ℝ) * (z_s2 * z_s2) + (m_wrap : ℝ) * (z_t0 * z_t0))) < theta_sep)
    (hhold_ge :
      theta_sep + tau ≤
        (g * ((m_hold : ℝ) * (z_s2 * z_s2))) / (gL + g * ((m_hold : ℝ) * (z_s2 * z_s2)))) :
    ol1Step g gL tau G_ring u z_ms3 sub2_c < theta_sep ∧
      theta_sep ≤ ol1Step g gL tau G_mono u z_ms3 sub2_c := by
  have hs2_sq : 0 ≤ z_s2 * z_s2 := mul_nonneg hs2 hs2
  have ht0_sq : 0 ≤ z_t0 * z_t0 := mul_nonneg ht0 ht0
  refine ⟨?_, ?_⟩
  · have hsum_r : G_ring.signedSum z_ms3 sub2_c = (m_hold : ℝ) * (z_s2 * z_s2) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGr]
      simp [TermSign.toReal, hz_s2]
    have hden_r :
        G_ring.denomSum z_ms3 sub2_c =
          (m_hold : ℝ) * (z_s2 * z_s2) + (m_wrap : ℝ) * (z_t0 * z_t0) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGr]
      simp [hz_s2, hz_t0, abs_of_nonneg hs2_sq, abs_of_nonneg ht0_sq]
    have ht_r :
        ol1Target g gL G_ring u z_ms3 sub2_c =
          (g * ((m_hold : ℝ) * (z_s2 * z_s2))) /
            (gL + g * ((m_hold : ℝ) * (z_s2 * z_s2) + (m_wrap : ℝ) * (z_t0 * z_t0))) := by
      unfold ol1Target
      rw [hu, hsum_r, hden_r]
      simp
    have hnum_nn : 0 ≤ g * ((m_hold : ℝ) * (z_s2 * z_s2)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m_hold) hs2_sq)
    have hden_pos :
        0 < gL + g * ((m_hold : ℝ) * (z_s2 * z_s2) + (m_wrap : ℝ) * (z_t0 * z_t0)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m_hold) hs2_sq)
            (mul_nonneg (Nat.cast_nonneg m_wrap) ht0_sq)))
    have hy_nn : 0 ≤ ol1Target g gL G_ring u z_ms3 sub2_c := by
      rw [ht_r]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht_r]; exact hwrap_lt)
  · have hsum_m : G_mono.signedSum z_ms3 sub2_c = (m_hold : ℝ) * (z_s2 * z_s2) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGm]
      simp [TermSign.toReal, hz_s2]
    have hden_m : G_mono.denomSum z_ms3 sub2_c = (m_hold : ℝ) * (z_s2 * z_s2) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGm]
      simp [hz_s2, abs_of_nonneg hs2_sq]
    have ht_m :
        ol1Target g gL G_mono u z_ms3 sub2_c =
          (g * ((m_hold : ℝ) * (z_s2 * z_s2))) / (gL + g * ((m_hold : ℝ) * (z_s2 * z_s2))) := by
      unfold ol1Target
      rw [hu, hsum_m, hden_m]
      simp
    unfold ol1Step
    rw [ht_m]
    exact shrinkTau_ge_of_add_le hsep hhold_ge

/-- **`MPD_04`: Learned-Habit Peer Shunt Suppresses Innate Cortical Babble While Preserving Novel Exploration.** -/
theorem MPD_04_learned_habit_peer_shunt_suppresses_innate_cortical_babble_while_preserving_novel_exploration
    {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau z_cort z_wake z_gp theta_babble theta_quench : ℝ)
    (m_cort m_sh : ℕ) (cort_c wake_c gp_peer_c prop_c : Fin N)
    (u z_novel z_learned : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hbab : 0 < theta_babble)
    (hcort : 0 ≤ z_cort) (hwake : 0 ≤ z_wake) (hgp : 0 ≤ z_gp)
    (hG : G.incoming prop_c =
      [⟨TermSign.pos, m_cort, [cort_c, wake_c]⟩, ⟨TermSign.zero, m_sh, [gp_peer_c, gp_peer_c]⟩])
    (hu : u prop_c = 0)
    (hzn_c : z_novel cort_c = z_cort) (hzn_w : z_novel wake_c = z_wake) (hzn_g : z_novel gp_peer_c = 0)
    (hzl_c : z_learned cort_c = z_cort) (hzl_w : z_learned wake_c = z_wake) (hzl_g : z_learned gp_peer_c = z_gp)
    (hnov_ge :
      theta_babble + tau ≤
        (g * ((m_cort : ℝ) * (z_cort * z_wake))) / (gL + g * ((m_cort : ℝ) * (z_cort * z_wake))))
    (hlrn_lt :
      (g * ((m_cort : ℝ) * (z_cort * z_wake))) /
        (gL + g * ((m_cort : ℝ) * (z_cort * z_wake) + (m_sh : ℝ) * (z_gp * z_gp))) < theta_quench) :
    theta_babble ≤ ol1Step g gL tau G u z_novel prop_c ∧
      ol1Step g gL tau G u z_learned prop_c < theta_quench := by
  have hcw : 0 ≤ z_cort * z_wake := mul_nonneg hcort hwake
  have hgp2 : 0 ≤ z_gp * z_gp := mul_nonneg hgp hgp
  refine ⟨?_, ?_⟩
  · have hsum_n : G.signedSum z_novel prop_c = (m_cort : ℝ) * (z_cort * z_wake) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzn_c, hzn_w]
    have hden_n : G.denomSum z_novel prop_c = (m_cort : ℝ) * (z_cort * z_wake) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzn_c, hzn_w, hzn_g, abs_of_nonneg hcw]
    have ht_n :
        ol1Target g gL G u z_novel prop_c =
          (g * ((m_cort : ℝ) * (z_cort * z_wake))) / (gL + g * ((m_cort : ℝ) * (z_cort * z_wake))) := by
      unfold ol1Target
      rw [hu, hsum_n, hden_n]
      simp
    unfold ol1Step
    rw [ht_n]
    exact shrinkTau_ge_of_add_le hbab hnov_ge
  · have hsum_l : G.signedSum z_learned prop_c = (m_cort : ℝ) * (z_cort * z_wake) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzl_c, hzl_w]
    have hden_l :
        G.denomSum z_learned prop_c =
          (m_cort : ℝ) * (z_cort * z_wake) + (m_sh : ℝ) * (z_gp * z_gp) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzl_c, hzl_w, hzl_g, abs_of_nonneg hcw, abs_of_nonneg hgp2]
    have ht_l :
        ol1Target g gL G u z_learned prop_c =
          (g * ((m_cort : ℝ) * (z_cort * z_wake))) /
            (gL + g * ((m_cort : ℝ) * (z_cort * z_wake) + (m_sh : ℝ) * (z_gp * z_gp))) := by
      unfold ol1Target
      rw [hu, hsum_l, hden_l]
      simp
    have hnum_nn : 0 ≤ g * ((m_cort : ℝ) * (z_cort * z_wake)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m_cort) hcw)
    have hden_pos :
        0 < gL + g * ((m_cort : ℝ) * (z_cort * z_wake) + (m_sh : ℝ) * (z_gp * z_gp)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m_cort) hcw)
            (mul_nonneg (Nat.cast_nonneg m_sh) hgp2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_learned prop_c := by
      rw [ht_l]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht_l]; exact hlrn_lt)

end Physis.Discrete.MultiPhaseDentateAndMilestone
