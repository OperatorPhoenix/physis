import Mathlib
import Arche.Core

/-!
# THEIA Visually-Framed Modal Stack Automaton, Retinal Visual-Flux Slate Reset, Nociceptive-Relief Re-Afference & Cohort Loop-Quorum Laws (`TheiaModalMenuStackAndVisualResetLaws`)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
of the six laws backing `physis_dynamics/modal_menu_stack_steering.py`,
`physis_dynamics/live_modal_menu_upgrader.py`, and
`physis_dynamics/discrete_modal.py` (`MMS_01–MMS_06`):

1. **`MMS_01` (`MMS_01_sticky_pay_only_slate_deadlocks_on_zero_pay_layer_pop_vs_visual_flux_reset_clears_slate`):**
   A `u_pay`-only rejection-slate latch `rj_req` (`G_sticky`) stays self-latched (`≥ theta_hold`)
   across a `u_pay = 0` modal stack pop (`z_pop pay_c = 0`, `z_pop dv_c = z_dv > 0`), self-vetoing
   the button required on the newly uncovered screen (e.g., `Up` on secondary modal `MAIN_MENU` after `B`
   from `Party`, or `D-pad` on Overworld after `B` from `Start`). Adding a pure positive-cone
   Retinal Visual-Flux reset shunt `(0, mv, [dv_c, dv_c])` (`G_vflux`) clears `rj_req < eps_clear`
   on every screen change (`z_dv > 0`) while holding `rj_req ≥ theta_hold` across `0`-pixel no-op
   sticks (`z_noop dv_c = 0`).
2. **`MMS_02` (`MMS_02_nociceptive_relief_reafference_sustains_zero_pay_stack_pop_with_zero_entry_farming`):**
   Pure positive-cone Nociceptive-Relief Re-Afference (`(1, mr, [lprev_c, dv_c, dv_c])` shunted by
   `(0, ml, [lnow_c, lnow_c])`) ignites `≥ theta_rel` when an action pops an aversive modal layer at
   `u_pay = 0` (`lprev = z_lp, lnow = 0, dv = z_dv`), evaluates to exact `0` on `0 → loss` menu
   entry (`z_open lprev_c = 0`, eliminating `Start → B` reward-farming attractors), and quenches
   `< eps_veto` under sustained punishment (`lnow = z_ln`).
3. **`MMS_03` (`MMS_03_foreground_modal_frame_gates_off_background_overworld_readout_and_shields_overworld_habit`):**
   A local foreground modal-frame detector `box_fg` preserves Overworld cortical readout
   `cr_ow ≥ theta_ow` when no modal box is present (`z_ow box_fg = 0`), while simultaneously
   quenching background Overworld readout `cr_ow < eps_quench` and shielding Overworld striatal
   erasure `si_ow < eps_shield` during partial screen occlusion (`z_mod box_fg = z_box`).
4. **`MMS_04` (`MMS_04_local_cursor_row_differential_separates_single_glyph_menu_states_under_macro_collision`):**
   When two distinct single-glyph (`8×8` `0xED`) cursor states (`z_A`, `z_B`) share the exact same
   coarse column luminance (`z_A mcol = z_B mcol = z_macro`, forcing `ol1Step ... z_A macro_c =
   ol1Step ... z_B macro_c`), peer-shunted local cursor-row differential channels (`curA_c`, `curB_c`)
   invert winners cleanly (`≥ theta_win` vs `< eps_lose`).
5. **`MMS_05` (`MMS_05_awake_motor_silence_urgency_eliminates_zero_output_catatonia_deadzone`):**
   Under heavy uniform inhibitory load (`z_inh`), un-boosted waking motor proposal `G_cat` collapses
   below actuation threshold (`< theta_act`), whereas `$S_7$-symmetric` awake motor-silence urgency
   `urg_c` (`G_urg`) ignites `≥ z_urg` when `act_any = 0`, lifts `prop_c ≥ theta_act` out of `0x0`
   catatonia, and auto-quenches `< eps_quiet` once any motor channel activates (`act_any = z_on`).
6. **`MMS_06` (`MMS_06_monotone_loop_quorum_alert_soundness_and_cooldown_hysteresis`):**
   The Cohort Loop-Quorum Alert predicate over `M` seats is monotone under pointwise seat-trap
   implication (`stuck₁ i → stuck₂ i`), emits zero false alarms below quorum (`count < Q`) or inside
   cooldown (`t_now < t_last + cd`), and fires deterministically whenever stuck seats meet quorum
   (`Q ≤ count`) and cooldown has elapsed (`t_last + cd ≤ t_now`).
-/

set_option autoImplicit false

namespace Physis.Discrete.ModalMenuStackAndVisualReset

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

private lemma filter_length_mono {α : Type*} (p q : α → Bool)
    (h : ∀ a : α, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p hd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hq : q hd with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih
      | true =>
        simp only [↓reduceIte, List.length_cons]
        exact Nat.le_succ_of_le ih
    | true =>
      have hq : q hd = true := h hd hp
      simp only [hq, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ ih

/-- **`MMS_01`: Sticky `u_pay`-Only Slate Deadlocks on `u_pay = 0` Layer Pop vs. Retinal Visual-Flux Reset Clears Slate.** -/
theorem MMS_01_sticky_pay_only_slate_deadlocks_on_zero_pay_layer_pop_vs_visual_flux_reset_clears_slate
    {N : ℕ} (G_sticky G_vflux : OneLawHypergraph N)
    (g gL tau z_rj z_dv theta_hold eps_clear : ℝ)
    (m2 m3 mp mv : ℕ) (rj_req pay_c dv_c : Fin N)
    (u z_pop z_noop : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hhold_pos : 0 < theta_hold)
    (hrj : 0 ≤ z_rj) (hdv : 0 ≤ z_dv)
    (hGs : G_sticky.incoming rj_req =
      [⟨TermSign.pos, m2, [rj_req, rj_req]⟩,
       ⟨TermSign.pos, m3, [rj_req, rj_req, rj_req]⟩,
       ⟨TermSign.zero, mp, [pay_c, pay_c]⟩])
    (hGv : G_vflux.incoming rj_req =
      [⟨TermSign.pos, m2, [rj_req, rj_req]⟩,
       ⟨TermSign.pos, m3, [rj_req, rj_req, rj_req]⟩,
       ⟨TermSign.zero, mp, [pay_c, pay_c]⟩,
       ⟨TermSign.zero, mv, [dv_c, dv_c]⟩])
    (hu : u rj_req = 0)
    (hzp_rj : z_pop rj_req = z_rj) (hzp_pay : z_pop pay_c = 0) (hzp_dv : z_pop dv_c = z_dv)
    (hzn_rj : z_noop rj_req = z_rj) (hzn_pay : z_noop pay_c = 0) (hzn_dv : z_noop dv_c = 0)
    (hhold :
      theta_hold + tau ≤
        (g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) /
          (gL + g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))))
    (hclear :
      (g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) /
        (gL + g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) + (mv : ℝ) * (z_dv * z_dv))) <
        eps_clear) :
    theta_hold ≤ ol1Step g gL tau G_sticky u z_pop rj_req ∧
      ol1Step g gL tau G_vflux u z_pop rj_req < eps_clear ∧
      theta_hold ≤ ol1Step g gL tau G_vflux u z_noop rj_req := by
  have hrj2 : 0 ≤ z_rj * z_rj := mul_nonneg hrj hrj
  have hrj3 : 0 ≤ z_rj * (z_rj * z_rj) := mul_nonneg hrj hrj2
  have hdv2 : 0 ≤ z_dv * z_dv := mul_nonneg hdv hdv
  refine ⟨?_, ?_, ?_⟩
  · have hsum :
        G_sticky.signedSum z_pop rj_req =
          (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGs]
      simp [TermSign.toReal, hzp_rj, hzp_pay]
    have hden :
        G_sticky.denomSum z_pop rj_req =
          (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGs]
      simp [hzp_rj, hzp_pay, abs_of_nonneg hrj2, abs_of_nonneg hrj3]
    have ht :
        ol1Target g gL G_sticky u z_pop rj_req =
          (g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) /
            (gL + g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hhold_pos hhold
  · have hsum :
        G_vflux.signedSum z_pop rj_req =
          (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGv]
      simp [TermSign.toReal, hzp_rj, hzp_pay, hzp_dv]
    have hden :
        G_vflux.denomSum z_pop rj_req =
          (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) + (mv : ℝ) * (z_dv * z_dv) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGv]
      simp [hzp_rj, hzp_pay, hzp_dv, abs_of_nonneg hrj2, abs_of_nonneg hrj3, abs_of_nonneg hdv2, add_assoc]
    have ht :
        ol1Target g gL G_vflux u z_pop rj_req =
          (g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) /
            (gL + g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) + (mv : ℝ) * (z_dv * z_dv))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    have hself_nn : 0 ≤ (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg m2) hrj2) (mul_nonneg (Nat.cast_nonneg m3) hrj3)
    have hnum_nn : 0 ≤ g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj))) :=
      mul_nonneg (le_of_lt hg) hself_nn
    have hden_pos :
        0 < gL + g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) + (mv : ℝ) * (z_dv * z_dv)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg) (add_nonneg hself_nn (mul_nonneg (Nat.cast_nonneg mv) hdv2)))
    have hy_nn : 0 ≤ ol1Target g gL G_vflux u z_pop rj_req := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hclear)
  · have hsum :
        G_vflux.signedSum z_noop rj_req =
          (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGv]
      simp [TermSign.toReal, hzn_rj, hzn_pay, hzn_dv]
    have hden :
        G_vflux.denomSum z_noop rj_req =
          (m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGv]
      simp [hzn_rj, hzn_pay, hzn_dv, abs_of_nonneg hrj2, abs_of_nonneg hrj3]
    have ht :
        ol1Target g gL G_vflux u z_noop rj_req =
          (g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) /
            (gL + g * ((m2 : ℝ) * (z_rj * z_rj) + (m3 : ℝ) * (z_rj * (z_rj * z_rj)))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hhold_pos hhold

/-- **`MMS_02`: Nociceptive-Relief Re-Afference Sustains `u_pay = 0` Stack Pop With Zero Entry Farming.** -/
theorem MMS_02_nociceptive_relief_reafference_sustains_zero_pay_stack_pop_with_zero_entry_farming
    {N : ℕ} (G_rel : OneLawHypergraph N)
    (g gL tau z_lp z_dv z_ln theta_rel eps_veto : ℝ)
    (mr ml : ℕ) (rel_c lprev_c lnow_c dv_c : Fin N)
    (u z_pop z_open z_pun : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hrel_pos : 0 < theta_rel)
    (hlp : 0 ≤ z_lp) (hdv : 0 ≤ z_dv) (hln : 0 ≤ z_ln)
    (hG : G_rel.incoming rel_c =
      [⟨TermSign.pos, mr, [lprev_c, dv_c, dv_c]⟩,
       ⟨TermSign.zero, ml, [lnow_c, lnow_c]⟩])
    (hu : u rel_c = 0)
    (hzp_lp : z_pop lprev_c = z_lp) (hzp_dv : z_pop dv_c = z_dv) (hzp_ln : z_pop lnow_c = 0)
    (hzo_lp : z_open lprev_c = 0)
    (hzu_lp : z_pun lprev_c = z_lp) (hzu_dv : z_pun dv_c = z_dv) (hzu_ln : z_pun lnow_c = z_ln)
    (hfire :
      theta_rel + tau ≤
        (g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) /
          (gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))))
    (hquench :
      (g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) /
        (gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln))) < eps_veto) :
    theta_rel ≤ ol1Step g gL tau G_rel u z_pop rel_c ∧
      ol1Step g gL tau G_rel u z_open rel_c = 0 ∧
      ol1Step g gL tau G_rel u z_pun rel_c < eps_veto := by
  have hprod : 0 ≤ z_lp * (z_dv * z_dv) := mul_nonneg hlp (mul_nonneg hdv hdv)
  have hln2 : 0 ≤ z_ln * z_ln := mul_nonneg hln hln
  refine ⟨?_, ?_, ?_⟩
  · have hsum : G_rel.signedSum z_pop rel_c = (mr : ℝ) * (z_lp * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzp_lp, hzp_dv, hzp_ln]
    have hden : G_rel.denomSum z_pop rel_c = (mr : ℝ) * (z_lp * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzp_lp, hzp_dv, hzp_ln, abs_of_nonneg hprod]
    have ht :
        ol1Target g gL G_rel u z_pop rel_c =
          (g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hrel_pos hfire
  · have hsum : G_rel.signedSum z_open rel_c = 0 := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzo_lp]
    have ht : ol1Target g gL G_rel u z_open rel_c = 0 := by
      unfold ol1Target
      rw [hu, hsum]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_zero_at_origin htau
  · have hsum : G_rel.signedSum z_pun rel_c = (mr : ℝ) * (z_lp * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzu_lp, hzu_dv, hzu_ln]
    have hden :
        G_rel.denomSum z_pun rel_c =
          (mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzu_lp, hzu_dv, hzu_ln, abs_of_nonneg hprod, abs_of_nonneg hln2]
    have ht :
        ol1Target g gL G_rel u z_pun rel_c =
          (g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mr : ℝ) * (z_lp * (z_dv * z_dv))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mr) hprod)
    have hden_pos :
        0 < gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mr) hprod)
            (mul_nonneg (Nat.cast_nonneg ml) hln2)))
    have hy_nn : 0 ≤ ol1Target g gL G_rel u z_pun rel_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hquench)

/-- **`MMS_03`: Foreground Modal Frame Gates Off Background Overworld Readout and Shields Overworld Habit.** -/
theorem MMS_03_foreground_modal_frame_gates_off_background_overworld_readout_and_shields_overworld_habit
    {N : ℕ} (G_fg : OneLawHypergraph N)
    (g gL tau z_eo z_box z_loss z_el z_pre theta_ow eps_quench eps_shield : ℝ)
    (md mf me : ℕ) (cr_ow si_ow eo_bg box_fg uloss_c elig_c pre_ow : Fin N)
    (u z_ow z_mod : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (how_pos : 0 < theta_ow)
    (heo : 0 ≤ z_eo) (hbox : 0 ≤ z_box) (hloss : 0 ≤ z_loss) (hel : 0 ≤ z_el) (hpre : 0 ≤ z_pre)
    (hG_cr : G_fg.incoming cr_ow =
      [⟨TermSign.pos, md, [eo_bg, eo_bg, eo_bg]⟩,
       ⟨TermSign.zero, mf, [box_fg, box_fg]⟩])
    (hG_si : G_fg.incoming si_ow =
      [⟨TermSign.pos, me, [uloss_c, elig_c, pre_ow]⟩,
       ⟨TermSign.zero, mf, [box_fg, box_fg]⟩])
    (hu_cr : u cr_ow = 0) (hu_si : u si_ow = 0)
    (hzo_eo : z_ow eo_bg = z_eo) (hzo_bx : z_ow box_fg = 0)
    (hzm_eo : z_mod eo_bg = z_eo) (hzm_bx : z_mod box_fg = z_box)
    (hzm_ls : z_mod uloss_c = z_loss) (hzm_el : z_mod elig_c = z_el) (hzm_pr : z_mod pre_ow = z_pre)
    (how_fire :
      theta_ow + tau ≤
        (g * ((md : ℝ) * (z_eo * (z_eo * z_eo)))) /
          (gL + g * ((md : ℝ) * (z_eo * (z_eo * z_eo)))))
    (hcr_quench :
      (g * ((md : ℝ) * (z_eo * (z_eo * z_eo)))) /
        (gL + g * ((md : ℝ) * (z_eo * (z_eo * z_eo)) + (mf : ℝ) * (z_box * z_box))) < eps_quench)
    (hsi_shield :
      (g * ((me : ℝ) * (z_loss * (z_el * z_pre)))) /
        (gL + g * ((me : ℝ) * (z_loss * (z_el * z_pre)) + (mf : ℝ) * (z_box * z_box))) < eps_shield) :
    theta_ow ≤ ol1Step g gL tau G_fg u z_ow cr_ow ∧
      ol1Step g gL tau G_fg u z_mod cr_ow < eps_quench ∧
      ol1Step g gL tau G_fg u z_mod si_ow < eps_shield := by
  have heo3 : 0 ≤ z_eo * (z_eo * z_eo) := mul_nonneg heo (mul_nonneg heo heo)
  have hbx2 : 0 ≤ z_box * z_box := mul_nonneg hbox hbox
  have her3 : 0 ≤ z_loss * (z_el * z_pre) := mul_nonneg hloss (mul_nonneg hel hpre)
  refine ⟨?_, ?_, ?_⟩
  · have hsum : G_fg.signedSum z_ow cr_ow = (md : ℝ) * (z_eo * (z_eo * z_eo)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_cr]
      simp [TermSign.toReal, hzo_eo, hzo_bx]
    have hden : G_fg.denomSum z_ow cr_ow = (md : ℝ) * (z_eo * (z_eo * z_eo)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_cr]
      simp [hzo_eo, hzo_bx, abs_of_nonneg heo3]
    have ht :
        ol1Target g gL G_fg u z_ow cr_ow =
          (g * ((md : ℝ) * (z_eo * (z_eo * z_eo)))) /
            (gL + g * ((md : ℝ) * (z_eo * (z_eo * z_eo)))) := by
      unfold ol1Target
      rw [hu_cr, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le how_pos how_fire
  · have hsum : G_fg.signedSum z_mod cr_ow = (md : ℝ) * (z_eo * (z_eo * z_eo)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_cr]
      simp [TermSign.toReal, hzm_eo, hzm_bx]
    have hden :
        G_fg.denomSum z_mod cr_ow =
          (md : ℝ) * (z_eo * (z_eo * z_eo)) + (mf : ℝ) * (z_box * z_box) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_cr]
      simp [hzm_eo, hzm_bx, abs_of_nonneg heo3, abs_of_nonneg hbx2]
    have ht :
        ol1Target g gL G_fg u z_mod cr_ow =
          (g * ((md : ℝ) * (z_eo * (z_eo * z_eo)))) /
            (gL + g * ((md : ℝ) * (z_eo * (z_eo * z_eo)) + (mf : ℝ) * (z_box * z_box))) := by
      unfold ol1Target
      rw [hu_cr, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((md : ℝ) * (z_eo * (z_eo * z_eo))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg md) heo3)
    have hden_pos :
        0 < gL + g * ((md : ℝ) * (z_eo * (z_eo * z_eo)) + (mf : ℝ) * (z_box * z_box)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg md) heo3)
            (mul_nonneg (Nat.cast_nonneg mf) hbx2)))
    have hy_nn : 0 ≤ ol1Target g gL G_fg u z_mod cr_ow := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hcr_quench)
  · have hsum : G_fg.signedSum z_mod si_ow = (me : ℝ) * (z_loss * (z_el * z_pre)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG_si]
      simp [TermSign.toReal, hzm_ls, hzm_el, hzm_pr, hzm_bx]
    have hden :
        G_fg.denomSum z_mod si_ow =
          (me : ℝ) * (z_loss * (z_el * z_pre)) + (mf : ℝ) * (z_box * z_box) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG_si]
      simp [hzm_ls, hzm_el, hzm_pr, hzm_bx, abs_of_nonneg her3, abs_of_nonneg hbx2]
    have ht :
        ol1Target g gL G_fg u z_mod si_ow =
          (g * ((me : ℝ) * (z_loss * (z_el * z_pre)))) /
            (gL + g * ((me : ℝ) * (z_loss * (z_el * z_pre)) + (mf : ℝ) * (z_box * z_box))) := by
      unfold ol1Target
      rw [hu_si, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((me : ℝ) * (z_loss * (z_el * z_pre))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg me) her3)
    have hden_pos :
        0 < gL + g * ((me : ℝ) * (z_loss * (z_el * z_pre)) + (mf : ℝ) * (z_box * z_box)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg me) her3)
            (mul_nonneg (Nat.cast_nonneg mf) hbx2)))
    have hy_nn : 0 ≤ ol1Target g gL G_fg u z_mod si_ow := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hsi_shield)

/-- **`MMS_04`: Local Cursor-Row Differential Separates Single-Glyph Menu States Under Macro Collision.** -/
theorem MMS_04_local_cursor_row_differential_separates_single_glyph_menu_states_under_macro_collision
    {N : ℕ} (G_cur : OneLawHypergraph N)
    (g gL tau z_macro z_hi z_lo theta_win eps_lose : ℝ)
    (mm mc ms : ℕ) (macro_c mcol curA_c curB_c subA subB : Fin N)
    (u z_A z_B : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hwin_pos : 0 < theta_win)
    (hhi : 0 ≤ z_hi) (hlo : 0 ≤ z_lo)
    (hGm : G_cur.incoming macro_c = [⟨TermSign.pos, mm, [mcol]⟩])
    (hGa : G_cur.incoming curA_c =
      [⟨TermSign.pos, mc, [subA, subA]⟩, ⟨TermSign.zero, ms, [subB, subB]⟩])
    (hGb : G_cur.incoming curB_c =
      [⟨TermSign.pos, mc, [subB, subB]⟩, ⟨TermSign.zero, ms, [subA, subA]⟩])
    (hu_m : u macro_c = 0) (hu_a : u curA_c = 0) (hu_b : u curB_c = 0)
    (hAm : z_A mcol = z_macro) (hBm : z_B mcol = z_macro)
    (hAa : z_A subA = z_hi) (hAb : z_A subB = z_lo)
    (hBa : z_B subA = z_lo) (hBb : z_B subB = z_hi)
    (hwin :
      theta_win + tau ≤
        (g * ((mc : ℝ) * (z_hi * z_hi))) /
          (gL + g * ((mc : ℝ) * (z_hi * z_hi) + (ms : ℝ) * (z_lo * z_lo))))
    (hlose :
      (g * ((mc : ℝ) * (z_lo * z_lo))) /
        (gL + g * ((mc : ℝ) * (z_lo * z_lo) + (ms : ℝ) * (z_hi * z_hi))) < eps_lose) :
    ol1Step g gL tau G_cur u z_A macro_c = ol1Step g gL tau G_cur u z_B macro_c ∧
      theta_win ≤ ol1Step g gL tau G_cur u z_A curA_c ∧
      ol1Step g gL tau G_cur u z_A curB_c < eps_lose ∧
      ol1Step g gL tau G_cur u z_B curA_c < eps_lose ∧
      theta_win ≤ ol1Step g gL tau G_cur u z_B curB_c := by
  have hhi2 : 0 ≤ z_hi * z_hi := mul_nonneg hhi hhi
  have hlo2 : 0 ≤ z_lo * z_lo := mul_nonneg hlo hlo
  have hnum_lo : 0 ≤ g * ((mc : ℝ) * (z_lo * z_lo)) :=
    mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mc) hlo2)
  have hden_lo : 0 < gL + g * ((mc : ℝ) * (z_lo * z_lo) + (ms : ℝ) * (z_hi * z_hi)) :=
    add_pos_of_pos_of_nonneg hgL
      (mul_nonneg (le_of_lt hg)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg mc) hlo2)
          (mul_nonneg (Nat.cast_nonneg ms) hhi2)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hGm, hu_m]
    simp [hAm, hBm]
  · have hsum : G_cur.signedSum z_A curA_c = (mc : ℝ) * (z_hi * z_hi) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGa]
      simp [TermSign.toReal, hAa, hAb]
    have hden : G_cur.denomSum z_A curA_c = (mc : ℝ) * (z_hi * z_hi) + (ms : ℝ) * (z_lo * z_lo) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGa]
      simp [hAa, hAb, abs_of_nonneg hhi2, abs_of_nonneg hlo2]
    have ht :
        ol1Target g gL G_cur u z_A curA_c =
          (g * ((mc : ℝ) * (z_hi * z_hi))) /
            (gL + g * ((mc : ℝ) * (z_hi * z_hi) + (ms : ℝ) * (z_lo * z_lo))) := by
      unfold ol1Target
      rw [hu_a, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hwin_pos hwin
  · have hsum : G_cur.signedSum z_A curB_c = (mc : ℝ) * (z_lo * z_lo) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGb]
      simp [TermSign.toReal, hAa, hAb]
    have hden : G_cur.denomSum z_A curB_c = (mc : ℝ) * (z_lo * z_lo) + (ms : ℝ) * (z_hi * z_hi) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGb]
      simp [hAa, hAb, abs_of_nonneg hhi2, abs_of_nonneg hlo2]
    have ht :
        ol1Target g gL G_cur u z_A curB_c =
          (g * ((mc : ℝ) * (z_lo * z_lo))) /
            (gL + g * ((mc : ℝ) * (z_lo * z_lo) + (ms : ℝ) * (z_hi * z_hi))) := by
      unfold ol1Target
      rw [hu_b, hsum, hden]
      simp
    have hy_nn : 0 ≤ ol1Target g gL G_cur u z_A curB_c := by
      rw [ht]
      exact div_nonneg hnum_lo (le_of_lt hden_lo)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hlose)
  · have hsum : G_cur.signedSum z_B curA_c = (mc : ℝ) * (z_lo * z_lo) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGa]
      simp [TermSign.toReal, hBa, hBb]
    have hden : G_cur.denomSum z_B curA_c = (mc : ℝ) * (z_lo * z_lo) + (ms : ℝ) * (z_hi * z_hi) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGa]
      simp [hBa, hBb, abs_of_nonneg hhi2, abs_of_nonneg hlo2]
    have ht :
        ol1Target g gL G_cur u z_B curA_c =
          (g * ((mc : ℝ) * (z_lo * z_lo))) /
            (gL + g * ((mc : ℝ) * (z_lo * z_lo) + (ms : ℝ) * (z_hi * z_hi))) := by
      unfold ol1Target
      rw [hu_a, hsum, hden]
      simp
    have hy_nn : 0 ≤ ol1Target g gL G_cur u z_B curA_c := by
      rw [ht]
      exact div_nonneg hnum_lo (le_of_lt hden_lo)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hlose)
  · have hsum : G_cur.signedSum z_B curB_c = (mc : ℝ) * (z_hi * z_hi) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGb]
      simp [TermSign.toReal, hBa, hBb]
    have hden : G_cur.denomSum z_B curB_c = (mc : ℝ) * (z_hi * z_hi) + (ms : ℝ) * (z_lo * z_lo) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGb]
      simp [hBa, hBb, abs_of_nonneg hhi2, abs_of_nonneg hlo2]
    have ht :
        ol1Target g gL G_cur u z_B curB_c =
          (g * ((mc : ℝ) * (z_hi * z_hi))) /
            (gL + g * ((mc : ℝ) * (z_hi * z_hi) + (ms : ℝ) * (z_lo * z_lo))) := by
      unfold ol1Target
      rw [hu_b, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hwin_pos hwin

/-- **`MMS_05`: Awake Motor-Silence Urgency Eliminates `0x0` Zero-Output Catatonia Dead-Zone.** -/
theorem MMS_05_awake_motor_silence_urgency_eliminates_zero_output_catatonia_deadzone
    {N : ℕ} (G_cat G_urg : OneLawHypergraph N)
    (g gL tau z_w z_inh z_urg z_on theta_act eps_quiet : ℝ)
    (mw mi mu ma mb : ℕ) (prop_c wake_c inh_c urg_c act_any : Fin N)
    (u z_cat z_boost z_act : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hact_pos : 0 < theta_act) (hurg_pos : 0 < z_urg)
    (hw : 0 ≤ z_w) (hinh : 0 ≤ z_inh) (hon : 0 ≤ z_on)
    (hGc : G_cat.incoming prop_c =
      [⟨TermSign.pos, mw, [wake_c]⟩, ⟨TermSign.zero, mi, [inh_c, inh_c]⟩])
    (hGu_u : G_urg.incoming urg_c =
      [⟨TermSign.pos, mu, [wake_c, wake_c]⟩, ⟨TermSign.zero, ma, [act_any, act_any]⟩])
    (hGu_p : G_urg.incoming prop_c =
      [⟨TermSign.pos, mw, [wake_c]⟩,
       ⟨TermSign.pos, mb, [wake_c, urg_c]⟩,
       ⟨TermSign.zero, mi, [inh_c, inh_c]⟩])
    (hu_p : u prop_c = 0) (hu_u : u urg_c = 0)
    (hzc_w : z_cat wake_c = z_w) (hzc_i : z_cat inh_c = z_inh) (hzc_a : z_cat act_any = 0)
    (hzb_w : z_boost wake_c = z_w) (hzb_i : z_boost inh_c = z_inh) (hzb_u : z_boost urg_c = z_urg)
    (hza_w : z_act wake_c = z_w) (hza_a : z_act act_any = z_on)
    (hcat_lt :
      (g * ((mw : ℝ) * z_w)) /
        (gL + g * ((mw : ℝ) * z_w + (mi : ℝ) * (z_inh * z_inh))) < theta_act)
    (hurg_fire :
      z_urg + tau ≤
        (g * ((mu : ℝ) * (z_w * z_w))) / (gL + g * ((mu : ℝ) * (z_w * z_w))))
    (hboost_ge :
      theta_act + tau ≤
        (g * ((mw : ℝ) * z_w + (mb : ℝ) * (z_w * z_urg))) /
          (gL + g * ((mw : ℝ) * z_w + (mb : ℝ) * (z_w * z_urg) + (mi : ℝ) * (z_inh * z_inh))))
    (hurg_quench :
      (g * ((mu : ℝ) * (z_w * z_w))) /
        (gL + g * ((mu : ℝ) * (z_w * z_w) + (ma : ℝ) * (z_on * z_on))) < eps_quiet) :
    ol1Step g gL tau G_cat u z_cat prop_c < theta_act ∧
      z_urg ≤ ol1Step g gL tau G_urg u z_cat urg_c ∧
      theta_act ≤ ol1Step g gL tau G_urg u z_boost prop_c ∧
      ol1Step g gL tau G_urg u z_act urg_c < eps_quiet := by
  have hw2 : 0 ≤ z_w * z_w := mul_nonneg hw hw
  have hinh2 : 0 ≤ z_inh * z_inh := mul_nonneg hinh hinh
  have hon2 : 0 ≤ z_on * z_on := mul_nonneg hon hon
  have hwurg : 0 ≤ z_w * z_urg := mul_nonneg hw (le_of_lt hurg_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : G_cat.signedSum z_cat prop_c = (mw : ℝ) * z_w := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGc]
      simp [TermSign.toReal, hzc_w, hzc_i]
    have hden : G_cat.denomSum z_cat prop_c = (mw : ℝ) * z_w + (mi : ℝ) * (z_inh * z_inh) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGc]
      simp [hzc_w, hzc_i, abs_of_nonneg hw, abs_of_nonneg hinh2]
    have ht :
        ol1Target g gL G_cat u z_cat prop_c =
          (g * ((mw : ℝ) * z_w)) /
            (gL + g * ((mw : ℝ) * z_w + (mi : ℝ) * (z_inh * z_inh))) := by
      unfold ol1Target
      rw [hu_p, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mw : ℝ) * z_w) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mw) hw)
    have hden_pos : 0 < gL + g * ((mw : ℝ) * z_w + (mi : ℝ) * (z_inh * z_inh)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mw) hw)
            (mul_nonneg (Nat.cast_nonneg mi) hinh2)))
    have hy_nn : 0 ≤ ol1Target g gL G_cat u z_cat prop_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hcat_lt)
  · have hsum : G_urg.signedSum z_cat urg_c = (mu : ℝ) * (z_w * z_w) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGu_u]
      simp [TermSign.toReal, hzc_w, hzc_a]
    have hden : G_urg.denomSum z_cat urg_c = (mu : ℝ) * (z_w * z_w) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGu_u]
      simp [hzc_w, hzc_a, abs_of_nonneg hw2]
    have ht :
        ol1Target g gL G_urg u z_cat urg_c =
          (g * ((mu : ℝ) * (z_w * z_w))) / (gL + g * ((mu : ℝ) * (z_w * z_w))) := by
      unfold ol1Target
      rw [hu_u, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hurg_pos hurg_fire
  · have hsum : G_urg.signedSum z_boost prop_c = (mw : ℝ) * z_w + (mb : ℝ) * (z_w * z_urg) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGu_p]
      simp [TermSign.toReal, hzb_w, hzb_u, hzb_i]
    have hden :
        G_urg.denomSum z_boost prop_c =
          (mw : ℝ) * z_w + (mb : ℝ) * (z_w * z_urg) + (mi : ℝ) * (z_inh * z_inh) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGu_p]
      simp [hzb_w, hzb_u, hzb_i, abs_of_nonneg hw, abs_of_nonneg hwurg, abs_of_nonneg hinh2, add_assoc]
    have ht :
        ol1Target g gL G_urg u z_boost prop_c =
          (g * ((mw : ℝ) * z_w + (mb : ℝ) * (z_w * z_urg))) /
            (gL + g * ((mw : ℝ) * z_w + (mb : ℝ) * (z_w * z_urg) + (mi : ℝ) * (z_inh * z_inh))) := by
      unfold ol1Target
      rw [hu_p, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hact_pos hboost_ge
  · have hsum : G_urg.signedSum z_act urg_c = (mu : ℝ) * (z_w * z_w) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGu_u]
      simp [TermSign.toReal, hza_w, hza_a]
    have hden : G_urg.denomSum z_act urg_c = (mu : ℝ) * (z_w * z_w) + (ma : ℝ) * (z_on * z_on) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGu_u]
      simp [hza_w, hza_a, abs_of_nonneg hw2, abs_of_nonneg hon2]
    have ht :
        ol1Target g gL G_urg u z_act urg_c =
          (g * ((mu : ℝ) * (z_w * z_w))) /
            (gL + g * ((mu : ℝ) * (z_w * z_w) + (ma : ℝ) * (z_on * z_on))) := by
      unfold ol1Target
      rw [hu_u, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mu : ℝ) * (z_w * z_w)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mu) hw2)
    have hden_pos : 0 < gL + g * ((mu : ℝ) * (z_w * z_w) + (ma : ℝ) * (z_on * z_on)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg mu) hw2)
            (mul_nonneg (Nat.cast_nonneg ma) hon2)))
    have hy_nn : 0 ≤ ol1Target g gL G_urg u z_act urg_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hurg_quench)

/-- **`MMS_06`: Monotone Cohort Loop-Quorum Alert Soundness and Cooldown Hysteresis.** -/
theorem MMS_06_monotone_loop_quorum_alert_soundness_and_cooldown_hysteresis
    {M : ℕ} (stuck₁ stuck₂ : Fin M → Bool) (Q t_now t_last cd : ℕ)
    (hmono : ∀ i : Fin M, stuck₁ i = true → stuck₂ i = true) :
    ((List.finRange M).filter (fun i => stuck₁ i)).length ≤
        ((List.finRange M).filter (fun i => stuck₂ i)).length ∧
      (((List.finRange M).filter (fun i => stuck₁ i)).length < Q →
        decide (Q ≤ ((List.finRange M).filter (fun i => stuck₁ i)).length ∧ t_last + cd ≤ t_now) = false) ∧
      (t_now < t_last + cd →
        decide (Q ≤ ((List.finRange M).filter (fun i => stuck₁ i)).length ∧ t_last + cd ≤ t_now) = false) ∧
      (Q ≤ ((List.finRange M).filter (fun i => stuck₂ i)).length →
        t_last + cd ≤ t_now →
        decide (Q ≤ ((List.finRange M).filter (fun i => stuck₂ i)).length ∧ t_last + cd ≤ t_now) = true) := by
  refine ⟨filter_length_mono stuck₁ stuck₂ hmono (List.finRange M), ?_, ?_, ?_⟩
  · intro hlt
    rw [decide_eq_false_iff_not]
    intro h
    exact absurd h.1 (not_le.mpr hlt)
  · intro hcd
    rw [decide_eq_false_iff_not]
    intro h
    exact absurd h.2 (not_le.mpr hcd)
  · intro hq hcd
    rw [decide_eq_true_iff]
    exact ⟨hq, hcd⟩

end Physis.Discrete.ModalMenuStackAndVisualReset
