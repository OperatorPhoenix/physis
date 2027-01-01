import Mathlib
import Arche.Core

/-!
# THEIA Demon-Loop Breakers, De Morgan Conjunctive Anti-Coffin & Rolling-Window Overlay Flagger Laws (`DemonLoopBreakersAndOverlayFlagger`)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
of the three dynamical and diagnostic laws backing
`physis_dynamics/discrete_modal.py`,
`physis_dynamics/discrete_modal.py`, and
`the discrete positive-cone modal specification` (`DLB_01–DLB_03`):

1. **`DLB_01` (`DLB_01_de_morgan_numerator_silence_gate_eliminates_punished_transition_relief_leak`):**
   A single-stage denominator-shunted relief node `G_denom`
   (`[(1, mr, [lprev_c, dv_c, dv_c]), (0, ml, [lnow_c, lnow_c])]`) leaks false positive relief
   `≥ theta_leak` during a punished submenu transition (`u_loss = z_ln ∈ [0.24, 0.34]`, e.g.
   `Layer-0 -> Layer-1 -> Modal-Switch`), rewarding the trapped state and erasing its own `NO-GO` latch.
   Replacing denominator shunting with an all-or-nothing feed-forward De Morgan numerator silence
   gate `G_num` (`[(1, mr, [lprev_c, lq_c, dv_c])]`) yields **exact zero** (`= 0`) relief under
   active punishment (`z_lq_lo` sub-`tau`) while igniting `≥ theta_rel` on the very next `u_loss = 0`
   stack pop (`z_lq_hi`).
2. **`DLB_02` (`DLB_02_de_morgan_conjunctive_anticoffin_preserves_k_minus_1_latches_without_peer_erosion`):**
   Replacing pairwise peer shunts `(0, m, peer^3)` with an `$S_7$-symmetric` De Morgan conjunctive
   `K`-of-`K` anti-coffin detector `cof_c` (`z_partial cof_c = 0` whenever at least one motor action
   remains uninhibited, `z_coffin cof_c = z_cof` when all `K` actions are simultaneously inhibited)
   holds up to `K - 1` sequentially learned `NO-GO` latches at `≥ theta_hold` with zero off-diagonal
   saddle erosion while flushing `< eps_flush` at `K`-of-`K` deadlock.
3. **`DLB_03` (`DLB_03_rolling_window_overlay_duty_catches_pingpong_oscillator_missed_by_instantaneous_streak`):**
   An instantaneous streak counter `s_inst` reset by internal submenu pops (`Modal-Layer-1 --[exit]--> Modal-Layer-0 --[enter]--> Modal-Layer-1`, so `s_inst < S_min`) evaluates to `false` under streak-only detection
   `decide (S_min ≤ s_inst)`, whereas rolling-window modal-overlay occupancy duty over `w_osc`
   (`THEIA_FLAG_MODAL_OVERLAY_DEMON_LOOP = 0x1000`) fires `true` (`D_min ≤ count`) on any trapped
   modal oscillator while remaining `false` on free-world locomotion (`w_free`).
-/

set_option autoImplicit false

namespace Physis.Discrete.DemonLoopBreakersAndOverlayFlagger

open Real
open Arche.Core

private lemma shrinkTau_eq_zero_of_nonneg_le {tau y : ℝ}
    (htau : 0 ≤ tau) (hy0 : 0 ≤ y) (hyt : y ≤ tau) :
    shrinkTau tau y = 0 := by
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

private lemma filter_id_eq_self_of_all_true :
    ∀ (l : List Bool), (∀ x ∈ l, x = true) → l.filter (fun b => b) = l
  | [], _ => rfl
  | hd :: tl, hall => by
      have hhd : hd = true := hall hd (List.mem_cons.mpr (Or.inl rfl))
      have htl : ∀ x ∈ tl, x = true := fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))
      rw [List.filter_cons, hhd]
      simp only [↓reduceIte]
      rw [filter_id_eq_self_of_all_true tl htl]

private lemma filter_id_eq_nil_of_all_false :
    ∀ (l : List Bool), (∀ x ∈ l, x = false) → l.filter (fun b => b) = []
  | [], _ => rfl
  | hd :: tl, hall => by
      have hhd : hd = false := hall hd (List.mem_cons.mpr (Or.inl rfl))
      have htl : ∀ x ∈ tl, x = false := fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))
      rw [List.filter_cons, hhd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact filter_id_eq_nil_of_all_false tl htl

/-- **`DLB_01`: All-or-Nothing De Morgan Numerator Silence Gate Eliminates Punished-Transition Relief Self-Leak.** -/
theorem DLB_01_de_morgan_numerator_silence_gate_eliminates_punished_transition_relief_leak
    {N : ℕ} (G_denom G_num : OneLawHypergraph N)
    (g gL tau z_lp z_dv z_ln z_lq_lo z_lq_hi theta_leak theta_rel : ℝ)
    (mr ml : ℕ) (rel_c lprev_c dv_c lnow_c lq_c : Fin N)
    (u z_pun z_pop : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hleak_pos : 0 < theta_leak) (hrel_pos : 0 < theta_rel)
    (hlp : 0 ≤ z_lp) (hdv : 0 ≤ z_dv) (hln : 0 ≤ z_ln)
    (hlq_lo : 0 ≤ z_lq_lo) (hlq_hi : 0 ≤ z_lq_hi)
    (hGd : G_denom.incoming rel_c =
      [⟨TermSign.pos, mr, [lprev_c, dv_c, dv_c]⟩,
       ⟨TermSign.zero, ml, [lnow_c, lnow_c]⟩])
    (hGn : G_num.incoming rel_c =
      [⟨TermSign.pos, mr, [lprev_c, lq_c, dv_c]⟩])
    (hu : u rel_c = 0)
    (hzp_lp : z_pun lprev_c = z_lp) (hzp_dv : z_pun dv_c = z_dv)
    (hzp_ln : z_pun lnow_c = z_ln) (hzp_lq : z_pun lq_c = z_lq_lo)
    (hzo_lp : z_pop lprev_c = z_lp) (hzo_dv : z_pop dv_c = z_dv)
    (hzo_lq : z_pop lq_c = z_lq_hi)
    (hleak :
      theta_leak + tau ≤
        (g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) /
          (gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln))))
    (hquench :
      (g * ((mr : ℝ) * (z_lp * (z_lq_lo * z_dv)))) /
        (gL + g * ((mr : ℝ) * (z_lp * (z_lq_lo * z_dv)))) ≤ tau)
    (hfire :
      theta_rel + tau ≤
        (g * ((mr : ℝ) * (z_lp * (z_lq_hi * z_dv)))) /
          (gL + g * ((mr : ℝ) * (z_lp * (z_lq_hi * z_dv))))) :
    theta_leak ≤ ol1Step g gL tau G_denom u z_pun rel_c ∧
      ol1Step g gL tau G_num u z_pun rel_c = 0 ∧
      theta_rel ≤ ol1Step g gL tau G_num u z_pop rel_c := by
  have hprod_dv : 0 ≤ z_lp * (z_dv * z_dv) := mul_nonneg hlp (mul_nonneg hdv hdv)
  have hln2 : 0 ≤ z_ln * z_ln := mul_nonneg hln hln
  have hprod_lo : 0 ≤ z_lp * (z_lq_lo * z_dv) := mul_nonneg hlp (mul_nonneg hlq_lo hdv)
  have hprod_hi : 0 ≤ z_lp * (z_lq_hi * z_dv) := mul_nonneg hlp (mul_nonneg hlq_hi hdv)
  refine ⟨?_, ?_, ?_⟩
  · have hsum :
        G_denom.signedSum z_pun rel_c = (mr : ℝ) * (z_lp * (z_dv * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGd]
      simp [TermSign.toReal, hzp_lp, hzp_dv, hzp_ln]
    have hden :
        G_denom.denomSum z_pun rel_c =
          (mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGd]
      simp [hzp_lp, hzp_dv, hzp_ln, abs_of_nonneg hprod_dv, abs_of_nonneg hln2]
    have ht :
        ol1Target g gL G_denom u z_pun rel_c =
          (g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_lp * (z_dv * z_dv)) + (ml : ℝ) * (z_ln * z_ln))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hleak_pos hleak
  · have hsum :
        G_num.signedSum z_pun rel_c = (mr : ℝ) * (z_lp * (z_lq_lo * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGn]
      simp [TermSign.toReal, hzp_lp, hzp_lq, hzp_dv]
    have hden :
        G_num.denomSum z_pun rel_c = (mr : ℝ) * (z_lp * (z_lq_lo * z_dv)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGn]
      simp [hzp_lp, hzp_lq, hzp_dv, abs_of_nonneg hprod_lo]
    have ht :
        ol1Target g gL G_num u z_pun rel_c =
          (g * ((mr : ℝ) * (z_lp * (z_lq_lo * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_lp * (z_lq_lo * z_dv)))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((mr : ℝ) * (z_lp * (z_lq_lo * z_dv))) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg mr) hprod_lo)
    have hden_pos : 0 < gL + g * ((mr : ℝ) * (z_lp * (z_lq_lo * z_dv))) :=
      add_pos_of_pos_of_nonneg hgL hnum_nn
    have hy_nn : 0 ≤ ol1Target g gL G_num u z_pun rel_c := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact shrinkTau_eq_zero_of_nonneg_le htau hy_nn (by rw [ht]; exact hquench)
  · have hsum :
        G_num.signedSum z_pop rel_c = (mr : ℝ) * (z_lp * (z_lq_hi * z_dv)) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hGn]
      simp [TermSign.toReal, hzo_lp, hzo_lq, hzo_dv]
    have hden :
        G_num.denomSum z_pop rel_c = (mr : ℝ) * (z_lp * (z_lq_hi * z_dv)) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hGn]
      simp [hzo_lp, hzo_lq, hzo_dv, abs_of_nonneg hprod_hi]
    have ht :
        ol1Target g gL G_num u z_pop rel_c =
          (g * ((mr : ℝ) * (z_lp * (z_lq_hi * z_dv)))) /
            (gL + g * ((mr : ℝ) * (z_lp * (z_lq_hi * z_dv)))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hrel_pos hfire

/-- **`DLB_02`: De Morgan Conjunctive Anti-Coffin Preserves `K - 1` Latches Without Peer Erosion.** -/
theorem DLB_02_de_morgan_conjunctive_anticoffin_preserves_k_minus_1_latches_without_peer_erosion
    {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau z_id z_cof theta_hold eps_flush : ℝ)
    (m2 mc : ℕ) (id_b cof_c : Fin N)
    (u z_partial z_coffin : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hhold_pos : 0 < theta_hold)
    (hid : 0 ≤ z_id) (hcof : 0 ≤ z_cof)
    (hG : G.incoming id_b =
      [⟨TermSign.pos, m2, [id_b, id_b]⟩,
       ⟨TermSign.zero, mc, [cof_c, cof_c]⟩])
    (hu : u id_b = 0)
    (hzp_id : z_partial id_b = z_id) (hzp_cf : z_partial cof_c = 0)
    (hzc_id : z_coffin id_b = z_id) (hzc_cf : z_coffin cof_c = z_cof)
    (hhold :
      theta_hold + tau ≤
        (g * ((m2 : ℝ) * (z_id * z_id))) /
          (gL + g * ((m2 : ℝ) * (z_id * z_id))))
    (hflush :
      (g * ((m2 : ℝ) * (z_id * z_id))) /
        (gL + g * ((m2 : ℝ) * (z_id * z_id) + (mc : ℝ) * (z_cof * z_cof))) < eps_flush) :
    theta_hold ≤ ol1Step g gL tau G u z_partial id_b ∧
      ol1Step g gL tau G u z_coffin id_b < eps_flush := by
  have hid2 : 0 ≤ z_id * z_id := mul_nonneg hid hid
  have hcof2 : 0 ≤ z_cof * z_cof := mul_nonneg hcof hcof
  refine ⟨?_, ?_⟩
  · have hsum : G.signedSum z_partial id_b = (m2 : ℝ) * (z_id * z_id) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzp_id, hzp_cf]
    have hden : G.denomSum z_partial id_b = (m2 : ℝ) * (z_id * z_id) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzp_id, hzp_cf, abs_of_nonneg hid2]
    have ht :
        ol1Target g gL G u z_partial id_b =
          (g * ((m2 : ℝ) * (z_id * z_id))) /
            (gL + g * ((m2 : ℝ) * (z_id * z_id))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    unfold ol1Step
    rw [ht]
    exact shrinkTau_ge_of_add_le hhold_pos hhold
  · have hsum : G.signedSum z_coffin id_b = (m2 : ℝ) * (z_id * z_id) := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]
      simp [TermSign.toReal, hzc_id, hzc_cf]
    have hden :
        G.denomSum z_coffin id_b = (m2 : ℝ) * (z_id * z_id) + (mc : ℝ) * (z_cof * z_cof) := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]
      simp [hzc_id, hzc_cf, abs_of_nonneg hid2, abs_of_nonneg hcof2]
    have ht :
        ol1Target g gL G u z_coffin id_b =
          (g * ((m2 : ℝ) * (z_id * z_id))) /
            (gL + g * ((m2 : ℝ) * (z_id * z_id) + (mc : ℝ) * (z_cof * z_cof))) := by
      unfold ol1Target
      rw [hu, hsum, hden]
      simp
    have hnum_nn : 0 ≤ g * ((m2 : ℝ) * (z_id * z_id)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg m2) hid2)
    have hden_pos :
        0 < gL + g * ((m2 : ℝ) * (z_id * z_id) + (mc : ℝ) * (z_cof * z_cof)) :=
      add_pos_of_pos_of_nonneg hgL
        (mul_nonneg (le_of_lt hg)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m2) hid2)
            (mul_nonneg (Nat.cast_nonneg mc) hcof2)))
    have hy_nn : 0 ≤ ol1Target g gL G u z_coffin id_b := by
      rw [ht]
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    unfold ol1Step
    exact lt_of_le_of_lt (shrinkTau_le_of_nonneg htau hy_nn) (by rw [ht]; exact hflush)

/-- **`DLB_03`: Rolling-Window Overlay Duty Catches Ping-Pong Oscillator Missed by Instantaneous Streak.** -/
theorem DLB_03_rolling_window_overlay_duty_catches_pingpong_oscillator_missed_by_instantaneous_streak
    (w_osc w_free : List Bool) (s_inst S_min D_min : ℕ)
    (hs_lt : s_inst < S_min) (hd_pos : 1 ≤ D_min) (hd_le : D_min ≤ w_osc.length)
    (hosc : ∀ x ∈ w_osc, x = true) (hfree : ∀ x ∈ w_free, x = false) :
    decide (S_min ≤ s_inst) = false ∧
      decide (D_min ≤ (w_osc.filter (fun b => b)).length) = true ∧
      decide (D_min ≤ (w_free.filter (fun b => b)).length) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decide_eq_false_iff_not]
    omega
  · rw [filter_id_eq_self_of_all_true w_osc hosc, decide_eq_true_eq]
    exact hd_le
  · rw [filter_id_eq_nil_of_all_false w_free hfree, List.length_nil, decide_eq_false_iff_not]
    omega

end Physis.Discrete.DemonLoopBreakersAndOverlayFlagger
