import Mathlib
import Arche.Core

/-!
# THEIA `210×160` VCMS Multi-Milestone Chapter Steering & Zero-Config `bounded-table` table Discovery Laws (`VCMSBoundedTableLaws`)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
of the six physical-seam, physiological sleep-consolidation, and binary `bounded-table` auto-discovery laws
backing `physis_dynamics/discrete_modal.py` and `physis_dynamics/discrete_modal.py`
(`VCD_01–VCD_06`):

1. **`VCD_01` (`VCD_01_local_lgn_off_center_surround_quenches_bright_lcd_blank_and_fires_on_dark_ink`):**
   On a bright-LCD screen (`p_val > 0`), a `100%` local `lgn_off` center-surround coordinate driven
   quadratically by local perimeter `per_c` and divisively shunted by local center `ctr_c` evaluates
   to exact `0` under NREM dark shutter (`per_c = 0`), remains strictly `< theta` on uniform bright
   blank LCD tiles (`ctr_c = per_c = p_val`, preventing common-mode cortical flood), and fires `≥ theta`
   on dark-ink room features (`ctr_c = c_ink`).
2. **`VCD_02` (`VCD_02_nrem_sleep_distillation_consolidates_waking_latch_with_zero_awake_slow_drift`):**
   Two-timescale `gs0 -> gd0_slow` physiological sleep consolidation incurs `0` awake drift on both
   unrecruited (`0 -> 0`) and consolidated (`z_eq -> z_eq`) slow latches when `s_gate = 0`, while
   NREM sleep (`s_gate = z_sg`) drives `gd0_slow` across `theta_sep` from `fast_c * sg_c`.
3. **`VCD_03` (`VCD_03_two_phase_dawn_deficit_resets_episodic_milestone_chain_while_preserving_consolidated_slow_synapse`):**
   At Two-Phase Night Harbor Dawn (`dawn_c = z_dawn`, `sg_c = 0`), divisive `dawn_c` shunting pushes
   episodic milestone working-memory latches strictly `< theta_sep` while leaving the consolidated
   slow synapse `slow_c = z_slow` invariant.
4. **`VCD_04` (`VCD_04_kill_before_read_ram_address_has_zero_cross_frame_state_dependence_and_projects_to_pure_mealy_output`):**
   Any state-memory address written before being read on every frame path (`writeOut w u`) carries zero
   cross-frame state dependence and projects soundly to a stateless Mealy output across all input traces.
5. **`VCD_05` (`VCD_05_sub_byte_reachable_constant_bit_projection_narrows_untyped_u8_wram_without_trace_drift`):**
   Whenever symbolic reachability `R` proves upper bits `c` of an untyped `UInt[8]` state-memory register stay
   fixed at `c0` along all reachable trajectories, projecting `(L × C) -> L` preserves all-time Mealy
   output traces identically across every input word `ws`.
6. **`VCD_06` (`VCD_06_bounded_pointer_table_auto_extraction_soundness_under_verified_prefix_bound`):**
   A `K`-entry table pointer/lookup table guarded by an unsigned prefix bound `idx < K` evaluates
   identically to its extracted `K`-way dispatch mux across all `idx : ℕ`.
-/

namespace Physis.Discrete.VCMSBoundedTableLaws

open Real
open Arche.Core

/-! ## §1. Local `lgn_off` Bright-LCD Contrast, NREM Sleep Distillation & Dawn Episodic Reset (`VCD_01–VCD_03`) -/

private lemma shrinkTau_zero_origin {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private lemma shrinkTau_le_self_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact hy

private lemma shrinkTau_ge_of_add_tau_le {tau out_lo y : ℝ}
    (hout : 0 < out_lo) (h : out_lo + tau ≤ y) :
    out_lo ≤ shrinkTau tau y := by
  unfold shrinkTau
  have hgt : tau < y := by linarith
  rw [if_pos hgt]
  linarith

private lemma pos_cone_gain_mono {g gL a b : ℝ}
    (hg : 0 < g) (hgL : 0 < gL) (ha : 0 ≤ a) (hab : a ≤ b) :
    (g * a) / (gL + g * a) ≤ (g * b) / (gL + g * b) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hda : 0 < gL + g * a := add_pos_of_pos_of_nonneg hgL (mul_nonneg (le_of_lt hg) ha)
  have hdb : 0 < gL + g * b := add_pos_of_pos_of_nonneg hgL (mul_nonneg (le_of_lt hg) hb)
  rw [div_le_div_iff₀ hda hdb]
  have hdiff : 0 ≤ g * gL * (b - a) :=
    mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hgL)) (sub_nonneg.mpr hab)
  nlinarith

/-- **`VCD_01`: Local `lgn_off` Center-Surround Quenches Bright-LCD Blank Background & Fires on Dark Ink.** -/
theorem VCD_01_local_lgn_off_center_surround_quenches_bright_lcd_blank_and_fires_on_dark_ink
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau p_val c_ink theta : ℝ)
    (m_per m_sh : ℕ) (per_c ctr_c lgn_c : Fin N)
    (u z_dark z_blank z_ink : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hp : 0 ≤ p_val) (hc_nn : 0 ≤ c_ink)
    (hG : G.incoming lgn_c =
      [⟨TermSign.pos, m_per, [per_c, per_c]⟩, ⟨TermSign.zero, m_sh, [ctr_c]⟩])
    (hu : u lgn_c = 0)
    (hdark_p : z_dark per_c = 0)
    (hblank_p : z_blank per_c = p_val) (hblank_c : z_blank ctr_c = p_val)
    (hink_p : z_ink per_c = p_val) (hink_c : z_ink ctr_c = c_ink)
    (hblank_lt :
      (g * ((m_per : ℝ) * (p_val * p_val))) /
        (gL + g * ((m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * p_val)) < theta)
    (hink_ge :
      theta + tau ≤
        (g * ((m_per : ℝ) * (p_val * p_val))) /
          (gL + g * ((m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * c_ink))) :
    ol1Step g gL tau G u z_dark lgn_c = 0 ∧
      ol1Step g gL tau G u z_blank lgn_c < theta ∧
      theta ≤ ol1Step g gL tau G u z_ink lgn_c := by
  have hp2_nn : 0 ≤ p_val * p_val := mul_nonneg hp hp
  refine ⟨?_, ?_, ?_⟩
  · have hsum_d : G.signedSum z_dark lgn_c = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hdark_p]
    have ht_d : ol1Target g gL G u z_dark lgn_c = 0 := by
      unfold ol1Target
      rw [hu, hsum_d]
      simp
    unfold ol1Step
    rw [ht_d]
    exact shrinkTau_zero_origin htau
  · have hsum_b : G.signedSum z_blank lgn_c = (m_per : ℝ) * (p_val * p_val) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hblank_p]
    have hden_b :
        G.denomSum z_blank lgn_c = (m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * p_val := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hblank_p, hblank_c, abs_of_nonneg hp, abs_of_nonneg hp2_nn]
    have ht_b :
        ol1Target g gL G u z_blank lgn_c =
          (g * ((m_per : ℝ) * (p_val * p_val))) /
            (gL + g * ((m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * p_val)) := by
      unfold ol1Target
      rw [hu, hsum_b, hden_b]
      simp
    have hnum_nn : 0 ≤ g * ((m_per : ℝ) * (p_val * p_val)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m_per) hp2_nn)
    have hden_pos :
        0 < gL + g * ((m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * p_val) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m_per) hp2_nn)
            (mul_nonneg (Nat.cast_nonneg m_sh) hp)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_blank lgn_c := by
      rw [ht_b]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_self_nonneg htau hy_nn) (by rw [ht_b]; exact hblank_lt)
  · have hsum_i : G.signedSum z_ink lgn_c = (m_per : ℝ) * (p_val * p_val) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hink_p]
    have hden_i :
        G.denomSum z_ink lgn_c = (m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * c_ink := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hink_p, hink_c, abs_of_nonneg hc_nn, abs_of_nonneg hp2_nn]
    have ht_i :
        ol1Target g gL G u z_ink lgn_c =
          (g * ((m_per : ℝ) * (p_val * p_val))) /
            (gL + g * ((m_per : ℝ) * (p_val * p_val) + (m_sh : ℝ) * c_ink)) := by
      unfold ol1Target
      rw [hu, hsum_i, hden_i]
      simp
    unfold ol1Step
    rw [ht_i]
    exact shrinkTau_ge_of_add_tau_le htheta hink_ge

/-- **`VCD_02`: NREM Sleep Distillation Consolidates Waking Latch with Zero Awake Slow Drift.** -/
theorem VCD_02_nrem_sleep_distillation_consolidates_waking_latch_with_zero_awake_slow_drift
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_eq z_fast z_sg theta_sep : ℝ)
    (m_hold m_dist : ℕ) (fast_c sg_c slow_c : Fin N)
    (u z_awake0 z_awake_eq z_nrem : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hsep : 0 < theta_sep)
    (hG : G.incoming slow_c =
      [⟨TermSign.pos, m_hold, [slow_c, slow_c]⟩, ⟨TermSign.pos, m_dist, [fast_c, sg_c]⟩])
    (hu : u slow_c = 0)
    (hz0_s : z_awake0 slow_c = 0) (hz0_sg : z_awake0 sg_c = 0)
    (hzeq_s : z_awake_eq slow_c = z_eq) (hzeq_sg : z_awake_eq sg_c = 0) (hzeq_nn : 0 ≤ z_eq)
    (heq_fp :
      shrinkTau tau ((g * ((m_hold : ℝ) * (z_eq * z_eq))) / (gL + g * ((m_hold : ℝ) * (z_eq * z_eq)))) = z_eq)
    (hnrem_s : 0 ≤ z_nrem slow_c) (hnrem_f : z_nrem fast_c = z_fast) (hnrem_sg : z_nrem sg_c = z_sg)
    (hfast : 0 ≤ z_fast) (hsg : 0 ≤ z_sg)
    (hign :
      theta_sep + tau ≤
        (g * ((m_dist : ℝ) * (z_fast * z_sg))) / (gL + g * ((m_dist : ℝ) * (z_fast * z_sg)))) :
    ol1Step g gL tau G u z_awake0 slow_c = 0 ∧
      ol1Step g gL tau G u z_awake_eq slow_c = z_eq ∧
      theta_sep ≤ ol1Step g gL tau G u z_nrem slow_c := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum0 : G.signedSum z_awake0 slow_c = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hz0_s, hz0_sg]
    have ht0 : ol1Target g gL G u z_awake0 slow_c = 0 := by
      unfold ol1Target
      rw [hu, hsum0]
      simp
    unfold ol1Step
    rw [ht0]
    exact shrinkTau_zero_origin htau
  · have hzeq2_nn : 0 ≤ z_eq * z_eq := mul_nonneg hzeq_nn hzeq_nn
    have hsum_eq : G.signedSum z_awake_eq slow_c = (m_hold : ℝ) * (z_eq * z_eq) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzeq_s, hzeq_sg]
    have hden_eq : G.denomSum z_awake_eq slow_c = (m_hold : ℝ) * (z_eq * z_eq) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzeq_s, hzeq_sg, abs_of_nonneg hzeq2_nn]
    have ht_eq :
        ol1Target g gL G u z_awake_eq slow_c =
          (g * ((m_hold : ℝ) * (z_eq * z_eq))) / (gL + g * ((m_hold : ℝ) * (z_eq * z_eq))) := by
      unfold ol1Target
      rw [hu, hsum_eq, hden_eq]
      simp
    unfold ol1Step
    rw [ht_eq]
    exact heq_fp
  · have hsq_nn : 0 ≤ z_nrem slow_c * z_nrem slow_c := mul_nonneg hnrem_s hnrem_s
    have hpr_nn : 0 ≤ z_fast * z_sg := mul_nonneg hfast hsg
    have hsum_n :
        G.signedSum z_nrem slow_c =
          (m_hold : ℝ) * (z_nrem slow_c * z_nrem slow_c) + (m_dist : ℝ) * (z_fast * z_sg) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hnrem_f, hnrem_sg]
    have hden_n :
        G.denomSum z_nrem slow_c =
          (m_hold : ℝ) * (z_nrem slow_c * z_nrem slow_c) + (m_dist : ℝ) * (z_fast * z_sg) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hnrem_f, hnrem_sg, abs_of_nonneg hsq_nn, abs_of_nonneg hpr_nn]
    have ht_n :
        ol1Target g gL G u z_nrem slow_c =
          (g * ((m_hold : ℝ) * (z_nrem slow_c * z_nrem slow_c) + (m_dist : ℝ) * (z_fast * z_sg))) /
            (gL + g * ((m_hold : ℝ) * (z_nrem slow_c * z_nrem slow_c) + (m_dist : ℝ) * (z_fast * z_sg))) := by
      unfold ol1Target
      rw [hu, hsum_n, hden_n]
      simp
    have ha_nn : 0 ≤ (m_dist : ℝ) * (z_fast * z_sg) :=
      mul_nonneg (Nat.cast_nonneg m_dist) hpr_nn
    have hhold_nn : 0 ≤ (m_hold : ℝ) * (z_nrem slow_c * z_nrem slow_c) :=
      mul_nonneg (Nat.cast_nonneg m_hold) hsq_nn
    have hab :
        (m_dist : ℝ) * (z_fast * z_sg) ≤
          (m_hold : ℝ) * (z_nrem slow_c * z_nrem slow_c) + (m_dist : ℝ) * (z_fast * z_sg) :=
      le_add_of_nonneg_left hhold_nn
    have hmono := pos_cone_gain_mono hg hgL ha_nn hab
    unfold ol1Step
    rw [ht_n]
    exact shrinkTau_ge_of_add_tau_le hsep (le_trans hign hmono)

/-- **`VCD_03`: Two-Phase Dawn Deficit Resets Episodic Milestone Chain While Preserving Consolidated Slow Synapse.** -/
theorem VCD_03_two_phase_dawn_deficit_resets_episodic_milestone_chain_while_preserving_consolidated_slow_synapse
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_ep z_slow z_dawn theta_sep : ℝ)
    (m_hold m_sh m_dist : ℕ) (ep_c slow_c dawn_c sg_c fast_c : Fin N)
    (u z_dawn_st : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hG_ep : G.incoming ep_c =
      [⟨TermSign.pos, m_hold, [ep_c, ep_c]⟩, ⟨TermSign.zero, m_sh, [dawn_c]⟩])
    (hG_slow : G.incoming slow_c =
      [⟨TermSign.pos, m_hold, [slow_c, slow_c]⟩, ⟨TermSign.pos, m_dist, [fast_c, sg_c]⟩])
    (hu_ep : u ep_c = 0) (hu_slow : u slow_c = 0)
    (hz_ep : z_dawn_st ep_c = z_ep) (hz_d : z_dawn_st dawn_c = z_dawn)
    (hz_sl : z_dawn_st slow_c = z_slow) (hz_sg : z_dawn_st sg_c = 0)
    (hep_nn : 0 ≤ z_ep) (hdawn_nn : 0 ≤ z_dawn) (hslow_nn : 0 ≤ z_slow)
    (hslow_fp :
      shrinkTau tau ((g * ((m_hold : ℝ) * (z_slow * z_slow))) / (gL + g * ((m_hold : ℝ) * (z_slow * z_slow)))) = z_slow)
    (herase :
      (g * ((m_hold : ℝ) * (z_ep * z_ep))) /
        (gL + g * ((m_hold : ℝ) * (z_ep * z_ep) + (m_sh : ℝ) * z_dawn)) < theta_sep) :
    ol1Step g gL tau G u z_dawn_st ep_c < theta_sep ∧
      ol1Step g gL tau G u z_dawn_st slow_c = z_slow := by
  refine ⟨?_, ?_⟩
  · have hep2_nn : 0 ≤ z_ep * z_ep := mul_nonneg hep_nn hep_nn
    have hsum_ep : G.signedSum z_dawn_st ep_c = (m_hold : ℝ) * (z_ep * z_ep) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_ep]
      simp [TermSign.toReal, hz_ep]
    have hden_ep :
        G.denomSum z_dawn_st ep_c = (m_hold : ℝ) * (z_ep * z_ep) + (m_sh : ℝ) * z_dawn := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_ep]
      simp [hz_ep, hz_d, abs_of_nonneg hep2_nn, abs_of_nonneg hdawn_nn]
    have ht_ep :
        ol1Target g gL G u z_dawn_st ep_c =
          (g * ((m_hold : ℝ) * (z_ep * z_ep))) /
            (gL + g * ((m_hold : ℝ) * (z_ep * z_ep) + (m_sh : ℝ) * z_dawn)) := by
      unfold ol1Target
      rw [hu_ep, hsum_ep, hden_ep]
      simp
    have hnum_nn : 0 ≤ g * ((m_hold : ℝ) * (z_ep * z_ep)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m_hold) hep2_nn)
    have hden_pos :
        0 < gL + g * ((m_hold : ℝ) * (z_ep * z_ep) + (m_sh : ℝ) * z_dawn) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m_hold) hep2_nn)
            (mul_nonneg (Nat.cast_nonneg m_sh) hdawn_nn)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_dawn_st ep_c := by
      rw [ht_ep]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_self_nonneg htau hy_nn) (by rw [ht_ep]; exact herase)
  · have hsl2_nn : 0 ≤ z_slow * z_slow := mul_nonneg hslow_nn hslow_nn
    have hsum_sl : G.signedSum z_dawn_st slow_c = (m_hold : ℝ) * (z_slow * z_slow) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_slow]
      simp [TermSign.toReal, hz_sl, hz_sg]
    have hden_sl : G.denomSum z_dawn_st slow_c = (m_hold : ℝ) * (z_slow * z_slow) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_slow]
      simp [hz_sl, hz_sg, abs_of_nonneg hsl2_nn]
    have ht_sl :
        ol1Target g gL G u z_dawn_st slow_c =
          (g * ((m_hold : ℝ) * (z_slow * z_slow))) / (gL + g * ((m_hold : ℝ) * (z_slow * z_slow))) := by
      unfold ol1Target
      rw [hu_slow, hsum_sl, hden_sl]
      simp
    unfold ol1Step
    rw [ht_sl]
    exact hslow_fp

/-! ## §2. Zero-Config `bounded-table` Binary Auto-Discovery & Sub-Byte ROBDD Bit-Level Narrowing (`VCD_04–VCD_06`) -/

private lemma kill_before_read_foldl_aux
    {W V U Y : Type*} (writeOut : W → U → V) (stepState : W → V → U → W)
    (readObs : W → V → U → Y) (fullStep : W × V → U → W × V) (fullObs : W × V → U → Y)
    (hstep : ∀ w v_old u, fullStep (w, v_old) u = (stepState w (writeOut w u) u, writeOut w u))
    (hobs : ∀ w v_old u, fullObs (w, v_old) u = readObs w (writeOut w u) u) :
    ∀ (ws : List U) (w : W) (v : V) (tr : List Y),
      (ws.foldl (fun (acc : (W × V) × List Y) u => (fullStep acc.1 u, acc.2 ++ [fullObs acc.1 u])) ((w, v), tr)).2 =
        (ws.foldl (fun (acc : W × List Y) u =>
          (stepState acc.1 (writeOut acc.1 u) u, acc.2 ++ [readObs acc.1 (writeOut acc.1 u) u])) (w, tr)).2 := by
  intro ws
  induction ws with
  | nil =>
    intro w v tr
    rfl
  | cons u us ih =>
    intro w v tr
    simp only [List.foldl_cons]
    rw [hstep w v u, hobs w v u]
    exact ih (stepState w (writeOut w u) u) (writeOut w u) (tr ++ [readObs w (writeOut w u) u])

/-- **`VCD_04`: Kill-Before-Read RAM Address Has Zero Cross-Frame State Dependence & Projects to Stateless Mealy Output.** -/
theorem VCD_04_kill_before_read_ram_address_has_zero_cross_frame_state_dependence_and_projects_to_pure_mealy_output
    {W V U Y : Type*} (writeOut : W → U → V) (stepState : W → V → U → W)
    (readObs : W → V → U → Y) (fullStep : W × V → U → W × V) (fullObs : W × V → U → Y)
    (hstep : ∀ w v_old u, fullStep (w, v_old) u = (stepState w (writeOut w u) u, writeOut w u))
    (hobs : ∀ w v_old u, fullObs (w, v_old) u = readObs w (writeOut w u) u)
    (w : W) (v1 v2 : V) (ws : List U) :
    (ws.foldl (fun (acc : (W × V) × List Y) u => (fullStep acc.1 u, acc.2 ++ [fullObs acc.1 u])) ((w, v1), [])).2 =
        (ws.foldl (fun (acc : W × List Y) u =>
          (stepState acc.1 (writeOut acc.1 u) u, acc.2 ++ [readObs acc.1 (writeOut acc.1 u) u])) (w, [])).2 ∧
      (ws.foldl (fun (acc : (W × V) × List Y) u => (fullStep acc.1 u, acc.2 ++ [fullObs acc.1 u])) ((w, v1), [])).2 =
        (ws.foldl (fun (acc : (W × V) × List Y) u => (fullStep acc.1 u, acc.2 ++ [fullObs acc.1 u])) ((w, v2), [])).2 := by
  have h1 := kill_before_read_foldl_aux writeOut stepState readObs fullStep fullObs hstep hobs ws w v1 []
  have h2 := kill_before_read_foldl_aux writeOut stepState readObs fullStep fullObs hstep hobs ws w v2 []
  exact ⟨h1, h1.trans h2.symm⟩

private lemma sub_byte_const_bit_foldl_aux
    {L C U Y : Type*} (c0 : C) (R : L × C → Prop)
    (stepL : L × C → U → L) (stepC : L × C → U → C) (obs : L × C → U → Y)
    (hR_const : ∀ l c, R (l, c) → c = c0)
    (hR_step : ∀ l c u, R (l, c) → R (stepL (l, c) u, stepC (l, c) u)) :
    ∀ (ws : List U) (l : L) (c : C) (tr : List Y),
      R (l, c) →
      (ws.foldl (fun (acc : (L × C) × List Y) u => ((stepL acc.1 u, stepC acc.1 u), acc.2 ++ [obs acc.1 u])) ((l, c), tr)).2 =
        (ws.foldl (fun (acc : L × List Y) u => (stepL (acc.1, c0) u, acc.2 ++ [obs (acc.1, c0) u])) (l, tr)).2 := by
  intro ws
  induction ws with
  | nil =>
    intro l c tr _
    rfl
  | cons u us ih =>
    intro l c tr hR
    have hc : c = c0 := hR_const l c hR
    subst hc
    have hR_nxt : R (stepL (l, c) u, stepC (l, c) u) := hR_step l c u hR
    simp only [List.foldl_cons]
    exact ih (stepL (l, c) u) (stepC (l, c) u) (tr ++ [obs (l, c) u]) hR_nxt

/-- **`VCD_05`: Sub-Byte Reachable Constant-Bit Projection Narrows Untyped `UInt[8]` state-memory Without Trace Drift.** -/
theorem VCD_05_sub_byte_reachable_constant_bit_projection_narrows_untyped_u8_wram_without_trace_drift
    {L C U Y : Type*} (c0 : C) (R : L × C → Prop)
    (stepL : L × C → U → L) (stepC : L × C → U → C) (obs : L × C → U → Y)
    (hR_const : ∀ l c, R (l, c) → c = c0)
    (hR_step : ∀ l c u, R (l, c) → R (stepL (l, c) u, stepC (l, c) u))
    (l : L) (c : C) (h0 : R (l, c)) (ws : List U) :
    (ws.foldl (fun (acc : (L × C) × List Y) u => ((stepL acc.1 u, stepC acc.1 u), acc.2 ++ [obs acc.1 u])) ((l, c), [])).2 =
      (ws.foldl (fun (acc : L × List Y) u => (stepL (acc.1, c0) u, acc.2 ++ [obs (acc.1, c0) u])) (l, [])).2 :=
  sub_byte_const_bit_foldl_aux c0 R stepL stepC obs hR_const hR_step ws l c [] h0

/-- **`VCD_06`: table Pointer-Table Auto-Extraction Soundness Under Verified Prefix Bound.** -/
theorem VCD_06_bounded_pointer_table_auto_extraction_soundness_under_verified_prefix_bound
    {S : Type*} (K : ℕ) (table : Fin K → S → S) (wall : S → S)
    (rawJump : ℕ → S → S)
    (hguard : ∀ idx s, rawJump idx s = if h : idx < K then table ⟨idx, h⟩ s else wall s)
    (extractedMux : ℕ → S → S)
    (hmux_in : ∀ (i : Fin K) (s : S), extractedMux i.val s = table i s)
    (hmux_oob : ∀ idx s, ¬ (idx < K) → extractedMux idx s = wall s)
    (idx : ℕ) (s : S) :
    rawJump idx s = extractedMux idx s := by
  by_cases hlt : idx < K
  · rw [hguard idx s, dif_pos hlt]
    exact (hmux_in ⟨idx, hlt⟩ s).symm
  · rw [hguard idx s, dif_neg hlt, hmux_oob idx s hlt]

end Physis.Discrete.VCMSBoundedTableLaws
