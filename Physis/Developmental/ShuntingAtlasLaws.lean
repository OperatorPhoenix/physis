import Mathlib

/-!
# Living Shunting-Conductance Atlas Laws (`ShuntingAtlasLaws`)

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]`) of the
minimal biophysical laws governing the **Living Shunting-Conductance Atlas of Charts**
(`relic/docs/working/shunting-atlas-minimal/PLAN.md`), unifying divisive GABA-A shunting
($E_S = 0$), NMDA $\text{Mg}^{2+}$ voltage-gated plasticity protection, Turrigiano-bounded
chart overlap, finite-time tonic-shunting deliberation exit (`PL4`), ON/OFF predictive-cancellation
chart-birth isolation, and `PW1b` open-conductance metabolic burn:

1. **Unconditional $\alpha < 1$ Shunting Stability & $[-1, 1]$ Invariant Box:**
   - `shunting_alpha_box_invariant`: for all $v \in [-1, 1]$, nonnegative conductances
     $g_E, g_I, g_S \ge 0$, positive leak $g_L > 0$, and positive step $\delta > 0$, the implicit
     equilibrium step $v' = v + \alpha(v^* - v)$ with $\alpha = \frac{\delta g_{\text{tot}}}{1 + \delta g_{\text{tot}}}$
     satisfies $\alpha \in (0, 1)$, $v^* \in [-1, 1]$, and $v' \in [-1, 1]$ unconditionally.
   - `explicitEuler_shunting_blowup_refutation` *(adversary)*: naive explicit Euler
     $v + \delta(g_E - g_{\text{tot}} v)$ exits $[-1, 1]$ for sufficiently large shunting $g_S$.

2. **Shunting–NMDA Plasticity-Protection Phase Transition:**
   - `shunting_zero_threshold_catastrophic_drift` *(no-threshold impossibility)*: at $\theta_{\text{NMDA}} = 0$,
     for every finite shunting conductance $g_S \ge 0$ and drift tolerance $\varepsilon > 0$, there exists
     a finite horizon $T \in \mathbb{N}$ where cumulative cross-chart drift exceeds $\varepsilon$.
   - `shunting_nmda_finite_zero_drift_and_breakthrough`: for any biophysical threshold
     $\theta \in (0, 1)$, finite shunting $g_S \ge g_E(\theta^{-1} - 1) - g_L$ clamps off-domain
     plasticity to **exact `0` cumulative drift for all $T \in \mathbb{N}$**, while strong relevant
     excitation $g_{E,\text{hi}} > \frac{\theta}{1 - \theta}(g_S + g_L)$ strictly breaks above $\theta$
     to re-open plasticity.

3. **Non-Extinguishing Bounded Overlap Partition Floor:**
   - `shunting_bounded_overlap_nonextinguishing`: Turrigiano-capped mutual shunting $g_{S,i} \le g_S^{\max}$
     maintains a strictly positive partition-of-unity overlap mass $\ge \frac{2 u_{\min}}{u_{\min} + g_S^{\max} + g_L} > 0$.
   - `unbounded_shunting_drives_overlap_arbitrarily_small` *(adversary)*: unbounded mutual shunting
     drives overlap mass strictly below any $\varepsilon > 0$ (mutual-shunt blackout).

4. **Finite-Deliberation Stalemate Exit (`PL4` Anti-Catatonia):**
   - `shunting_tonic_deliberation_finite_exit`: urgency-relaxed tonic basal-ganglia shunting
     $g_S(T) = \frac{g_{S,0}}{1 + \beta T r}$ drives motor equilibrium strictly past any reachable
     commitment threshold $\theta_M < \frac{g_{E,M}}{g_{E,M} + g_L}$ in finite time $T \in \mathbb{N}$.
   - `static_high_tonic_shunting_traps_catatonia` *(adversary)*: static unrelaxed shunting traps
     equilibrium strictly below $\theta_M$ forever.

5. **ON/OFF Predictive-Cancellation Birth Isolation Boundary:**
   - `shunting_on_off_birth_cancellation_boundary`: whenever $1 - c \le \theta < c$, NMDA-thresholded
     new-chart birth exhibits **exact `0` old-cue bleed** and **strictly positive novel OFF-residual binding**.
   - `poor_cancellation_bleeds_old_cue_into_new_chart` *(adversary)*: whenever $1 - c > \theta$,
     uncanceled old-cue residue leaks strictly positively into the newly recruited chart.

6. **`PW1b` Open-Conductance Burn Separation (Paralysis vs. Calm):**
   - `opposingConductances_zeroNetEquilibrium_strictPositiveBurn`: equal opposing drive
     $g_E = g_I = M > 0$ produces the exact same zero membrane equilibrium $v^* = 0$ as calm rest
     ($g_E = g_I = 0$), while incurring strictly greater open-conductance ion burn by $2M > 0$.

7. **Suprathreshold PV+ `S`-Cell Winner-Take-Few Dynamics (`Run 16`–`Run 25`):**
   - `suprathresholdPV_zeroBackChoking_isolatedWinner`: driving lateral PV+ shunting from
     suprathreshold NMDA activity $\max(0, \phi - \theta)$ clamps rivals $\phi_B^* \le \theta$,
     leaving exact `0` back-shunt on the isolated winner $\phi_A^*$ ($O(1)$ independent of $K$).
   - `subthresholdPV_backChokes_isolatedWinner` *(adversary)*: unthresholded linear PV+ drive
     $\beta \phi_B$ strictly depresses the winner below its isolated equilibrium $g_A / (g_A + g_L)$.
   - `suprathresholdPV_symmetricTie_staysAboveThreshold`: under suprathreshold symmetric drive
     $\theta < g / (g + g_L)$, any symmetric fixed point $\phi_{\text{sym}} \ge 0$ stays strictly
     above $\theta$, preserving `PW1b` conflict burn and deliberation.
   - `suprathresholdPV_pitchfork_and_hysteresisSwitchBound`: exact pitchfork threshold
     $\beta > g / \phi_{\text{sym}}^2 \iff \text{lateral sensitivity} > 1$, paired with the exact
     hysteresis switch ceiling clamping rival $g_A \le \frac{\theta}{1-\theta}(\beta(\phi_B-\theta)+g_L)$.

8. **Half-Wave Dale TD Arbitrage vs. Pointwise Somatic `PL2+` (`Run 26C` -> `Run 27`):**
   - `halfWaveDale_breaks_scalarPL2_telescoping` *(adversary)*: scalar `PL2` telescoping
     ($\delta_{\text{leave}} + \delta_{\text{return}} \le 0$) still pumps unbounded positive credit
     $> M$ under half-wave Dale rectification $\max(0, \delta)$ across alternating zero-pay cycles.
   - `pointwiseSomatic_zeroPay_zeroHalfWaveArbitrage`: pointwise somatic waking valence
     ($r_i = 0$ on every zero-pay step, deadzone $dz \ge 0$) produces exact `0` half-wave credit on
     both E and I channels over every horizon.
   - `bellmanExtinction_halfWaveTransient_geometricBound`: even under strict Bellman contraction
     ($0 < \gamma < 1$), the $N$-cycle half-wave transient equals
     $\gamma V_0 (1 - \gamma^{2N}) / (1 - \gamma^2) < \gamma V_0 / (1 - \gamma^2)$.
-/

set_option autoImplicit false

namespace Physis.Developmental

/-! ## §1. Unconditional $\alpha < 1$ Shunting-Conductance Stability & $[-1, 1]$ Invariant Box -/

/-- Exact total conductance $g_{\text{tot}} = g_E + g_I + g_S + g_L$. -/
def shuntingTotalConductance (gE gI gS gL : ℝ) : ℝ :=
  gE + gI + gS + gL

/-- Exact shunting membrane equilibrium $v^* = (g_E - g_I) / g_{\text{tot}}$. -/
noncomputable def shuntingEquilibrium (gE gI gS gL : ℝ) : ℝ :=
  (gE - gI) / shuntingTotalConductance gE gI gS gL

/-- Unconditionally contractive step gain $\alpha = (\delta g_{\text{tot}}) / (1 + \delta g_{\text{tot}})$. -/
noncomputable def shuntingAlpha (gE gI gS gL dt : ℝ) : ℝ :=
  let gTot := shuntingTotalConductance gE gI gS gL
  (dt * gTot) / (1 + dt * gTot)

/-- Implicit equilibrium shunting step $v' = v + \alpha(v^* - v)$. -/
noncomputable def shuntingStep (v gE gI gS gL dt : ℝ) : ℝ :=
  v + shuntingAlpha gE gI gS gL dt * (shuntingEquilibrium gE gI gS gL - v)

/-- **Unconditional Shunting Stability & Invariant Box:**
For any $v \in [-1, 1]$, nonnegative conductances $g_E, g_I, g_S \ge 0$, leak $g_L > 0$, and step
$\delta > 0$, we have $0 < \alpha < 1$, $v^* \in [-1, 1]$, and $v' \in [-1, 1]$ with zero CFL ceiling. -/
theorem shunting_alpha_box_invariant
    (v gE gI gS gL dt : ℝ)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (hE : 0 ≤ gE) (hI : 0 ≤ gI) (hS : 0 ≤ gS)
    (hL : 0 < gL) (hdt : 0 < dt) :
    let gTot := gE + gI + gS + gL
    let vStar := (gE - gI) / gTot
    let alpha := (dt * gTot) / (1 + dt * gTot)
    (0 < alpha ∧ alpha < 1) ∧
    (-1 ≤ vStar ∧ vStar ≤ 1) ∧
    (-1 ≤ v + alpha * (vStar - v) ∧ v + alpha * (vStar - v) ≤ 1) := by
  intro gTot vStar alpha
  have hgTot_pos : 0 < gTot := by dsimp [gTot]; linarith
  have hdtg_pos : 0 < dt * gTot := mul_pos hdt hgTot_pos
  have hden_pos : 0 < 1 + dt * gTot := by linarith
  have halpha_pos : 0 < alpha := div_pos hdtg_pos hden_pos
  have halpha_lt1 : alpha < 1 := by
    dsimp [alpha]
    rw [div_lt_one hden_pos]
    linarith
  have hvStar_ge : -1 ≤ vStar := by
    dsimp [vStar]
    rw [le_div_iff₀ hgTot_pos]
    dsimp [gTot]
    linarith
  have hvStar_le : vStar ≤ 1 := by
    dsimp [vStar]
    rw [div_le_iff₀ hgTot_pos]
    dsimp [gTot]
    linarith
  have h1ma_pos : 0 ≤ 1 - alpha := by linarith
  have halpha_nn : 0 ≤ alpha := le_of_lt halpha_pos
  have hconv : v + alpha * (vStar - v) = (1 - alpha) * v + alpha * vStar := by ring
  refine ⟨⟨halpha_pos, halpha_lt1⟩, ⟨hvStar_ge, hvStar_le⟩, ?_, ?_⟩
  · rw [hconv]
    have h1 : (1 - alpha) * (-1) ≤ (1 - alpha) * v := mul_le_mul_of_nonneg_left hv1 h1ma_pos
    have h2 : alpha * (-1) ≤ alpha * vStar := mul_le_mul_of_nonneg_left hvStar_ge halpha_nn
    linarith
  · rw [hconv]
    have h1 : (1 - alpha) * v ≤ (1 - alpha) * 1 := mul_le_mul_of_nonneg_left hv2 h1ma_pos
    have h2 : alpha * vStar ≤ alpha * 1 := mul_le_mul_of_nonneg_left hvStar_le halpha_nn
    linarith

/-- **Adversary (Explicit Euler CFL Blowup):**
With $v = 1$, $g_E = g_I = 0$, $g_L > 0$, $\delta > 0$, naive explicit Euler
$v_{\text{Euler}} = v + \delta(0 - (g_S + g_L)v) = 1 - \delta(g_S + g_L)$ exits $[-1, 1]$
strictly below $-1$ as soon as $g_S > 2/\delta - g_L$. -/
theorem explicitEuler_shunting_blowup_refutation
    (gL dt gS : ℝ) (hdt : 0 < dt) (hbig : 2 / dt - gL < gS) :
    1 - dt * (gS + gL) < -1 := by
  have hmul : dt * (2 / dt - gL) < dt * gS := mul_lt_mul_of_pos_left hbig hdt
  have hcancel : dt * (2 / dt - gL) = 2 - dt * gL := by
    field_simp [ne_of_gt hdt]
  rw [hcancel] at hmul
  linarith

/-! ## §2. Shunting–NMDA Plasticity-Protection Phase Transition -/

/-- **No-Threshold Catastrophic Drift ($\theta_{\text{NMDA}} = 0$):**
For any positive leak/excitation $g_E, g_L > 0$, learning rate $\eta > 0$, and *any* finite
shunting conductance $g_S \ge 0$, no finite $g_S$ prevents cumulative cross-chart drift from
exceeding any tolerance $\varepsilon > 0$ within a finite horizon $T \in \mathbb{N}$. -/
theorem shunting_zero_threshold_catastrophic_drift
    (gE gL eta gS eps : ℝ)
    (hE : 0 < gE) (hL : 0 < gL) (heta : 0 < eta) (hS : 0 ≤ gS) (_heps : 0 < eps) :
    ∃ T : ℕ, (T : ℝ) * eta * (gE / (gE + gS + gL)) > eps := by
  have hden : 0 < gE + gS + gL := by linarith
  have hstep : 0 < eta * (gE / (gE + gS + gL)) := mul_pos heta (div_pos hE hden)
  obtain ⟨T, hT⟩ := exists_nat_gt (eps / (eta * (gE / (gE + gS + gL))))
  refine ⟨T, ?_⟩
  have h1 : eps < (T : ℝ) * (eta * (gE / (gE + gS + gL))) := (div_lt_iff₀ hstep).mp hT
  linarith

/-- **Shunting–NMDA Zero-Forgetting Phase Transition & Plasticity Breakthrough:**
For any biophysical threshold $\theta \in (0, 1)$, a finite shunting conductance
$g_S \ge g_E(\theta^{-1} - 1) - g_L$ clamps the off-domain membrane potential $\le \theta$,
producing **exact `0` cumulative cross-chart drift for every horizon $T \in \mathbb{N}$**,
while sufficiently strong relevant excitation $g_{E,\text{hi}} > \frac{\theta}{1 - \theta}(g_S + g_L)$
still breaks strictly above $\theta$ to re-open plasticity. -/
theorem shunting_nmda_finite_zero_drift_and_breakthrough
    (gE gL eta gS theta : ℝ)
    (hE : 0 < gE) (hL : 0 < gL) (hS : 0 ≤ gS)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hclamp : gS ≥ gE * (theta⁻¹ - 1) - gL) :
    (∀ T : ℕ, (T : ℝ) * eta * max (gE / (gE + gS + gL) - theta) 0 = 0) ∧
    (∀ gEhi : ℝ, gEhi > (theta / (1 - theta)) * (gS + gL) → gEhi / (gEhi + gS + gL) > theta) := by
  have hden : 0 < gE + gS + gL := by linarith
  have h1mt : 0 < 1 - theta := by linarith
  constructor
  · intro T
    have hle : gE / (gE + gS + gL) ≤ theta := by
      rw [div_le_iff₀ hden]
      have hmul : theta * (gE * (theta⁻¹ - 1) - gL) ≤ theta * gS :=
        mul_le_mul_of_nonneg_left hclamp (le_of_lt ht0)
      have hsimp : theta * (gE * (theta⁻¹ - 1) - gL) = gE - theta * gE - theta * gL := by
        have htne : theta ≠ 0 := ne_of_gt ht0
        field_simp [htne]
      rw [hsimp] at hmul
      linarith
    have hmax : max (gE / (gE + gS + gL) - theta) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    ring
  · intro gEhi hhi
    have hgSL_pos : 0 < gS + gL := by linarith
    have hbound_pos : 0 < (theta / (1 - theta)) * (gS + gL) :=
      mul_pos (div_pos ht0 h1mt) hgSL_pos
    have hgEhi_pos : 0 < gEhi := lt_trans hbound_pos hhi
    have hden_hi : 0 < gEhi + gS + gL := by linarith
    rw [gt_iff_lt, lt_div_iff₀ hden_hi]
    have hmul : (1 - theta) * ((theta / (1 - theta)) * (gS + gL)) < (1 - theta) * gEhi :=
      mul_lt_mul_of_pos_left hhi h1mt
    have hsimp : (1 - theta) * ((theta / (1 - theta)) * (gS + gL)) = theta * (gS + gL) := by
      field_simp [ne_of_gt h1mt]
    rw [hsimp] at hmul
    linarith

/-! ## §3. Non-Extinguishing Bounded Overlap Partition Floor -/

/-- **Non-Extinguishing Overlap Floor (Turrigiano-Bounded Mutual Shunting):**
When two overlapping charts receive $g_{E,1}, g_{E,2} \ge u_{\min} > 0$ and mutual cross-shunting
is bounded above by $g_S^{\max}$, their combined partition mass is strictly bounded below by
$\frac{2 u_{\min}}{u_{\min} + g_S^{\max} + g_L} > 0$ (no mutual-shunt blackout). -/
theorem shunting_bounded_overlap_nonextinguishing
    (gE1 gE2 uMin gS1 gS2 gSmax gL : ℝ)
    (hu : 0 < uMin) (hE1 : uMin ≤ gE1) (hE2 : uMin ≤ gE2)
    (hS1_0 : 0 ≤ gS1) (hS2_0 : 0 ≤ gS2)
    (hS1 : gS1 ≤ gSmax) (hS2 : gS2 ≤ gSmax) (hL : 0 < gL) :
    gE1 / (gE1 + gS1 + gL) + gE2 / (gE2 + gS2 + gL) ≥ (2 * uMin) / (uMin + gSmax + gL) ∧
    (2 * uMin) / (uMin + gSmax + gL) > 0 := by
  have hgSmax_nn : 0 ≤ gSmax := le_trans hS1_0 hS1
  have hden0 : 0 < uMin + gSmax + gL := by linarith
  have hmono : ∀ gE gS : ℝ, uMin ≤ gE → 0 ≤ gS → gS ≤ gSmax →
      uMin / (uMin + gSmax + gL) ≤ gE / (gE + gS + gL) := by
    intro gE gS hE hS0 hSm
    have hden : 0 < gE + gS + gL := by linarith
    rw [div_le_div_iff₀ hden0 hden]
    have h1 : uMin * (gS + gL) ≤ gE * (gSmax + gL) := by
      have ha : uMin * (gS + gL) ≤ uMin * (gSmax + gL) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu)
      have hb : uMin * (gSmax + gL) ≤ gE * (gSmax + gL) :=
        mul_le_mul_of_nonneg_right hE (by linarith)
      exact le_trans ha hb
    linarith
  have h1 := hmono gE1 gS1 hE1 hS1_0 hS1
  have h2 := hmono gE2 gS2 hE2 hS2_0 hS2
  constructor
  · have hsum : (2 * uMin) / (uMin + gSmax + gL) =
        uMin / (uMin + gSmax + gL) + uMin / (uMin + gSmax + gL) := by ring
    linarith
  · exact div_pos (by linarith) hden0

/-- **Adversary (Unbounded Mutual-Shunt Blackout):**
Without a Turrigiano cap on $g_S$, for any $g_E > 0$, $g_L > 0$, and any $\varepsilon > 0$,
there exists a mutual shunting conductance $g_S > 0$ pushing $g_E / (g_E + g_S + g_L) < \varepsilon$. -/
theorem unbounded_shunting_drives_overlap_arbitrarily_small
    (gE gL eps : ℝ) (hE : 0 < gE) (hL : 0 < gL) (heps : 0 < eps) :
    ∃ gS : ℝ, 0 < gS ∧ gE / (gE + gS + gL) < eps := by
  refine ⟨gE / eps + 1, by positivity, ?_⟩
  have hden : 0 < gE + (gE / eps + 1) + gL := by positivity
  rw [div_lt_iff₀ hden]
  have hcancel : eps * (gE / eps) = gE := by field_simp [ne_of_gt heps]
  have hexp : eps * (gE + (gE / eps + 1) + gL) = eps * gE + eps * (gE / eps) + eps + eps * gL := by
    ring
  rw [hexp, hcancel]
  have : 0 < eps * gE + eps + eps * gL := by positivity
  linarith

/-! ## §4. Finite-Deliberation Stalemate Exit (`PL4` Anti-Catatonia) -/

/-- **Finite-Deliberation Stalemate Exit (`PL4`):**
Under urgency-relaxed tonic basal-ganglia shunting $g_S(T) = g_{S,0} / (1 + \beta T r)$, any active
motor drive $g_{E,M} > 0$ crosses any reachable commitment threshold $\theta_M < g_{E,M}/(g_{E,M}+g_L)$
in a finite number of ticks $T \in \mathbb{N}$. -/
theorem shunting_tonic_deliberation_finite_exit
    (gEM gL gS0 beta r thetaM : ℝ)
    (hE : 0 < gEM) (hL : 0 < gL) (hS0 : 0 < gS0)
    (hbeta : 0 < beta) (hr : 0 < r)
    (ht0 : 0 < thetaM) (ht1 : thetaM < gEM / (gEM + gL)) :
    ∃ T : ℕ, gEM / (gEM + gS0 / (1 + beta * (T : ℝ) * r) + gL) > thetaM := by
  have hEL : 0 < gEM + gL := by linarith
  have hmargin_pos : 0 < gEM - thetaM * (gEM + gL) := by
    have hlt := (lt_div_iff₀ hEL).mp ht1
    linarith
  have hslack_pos : 0 < (gEM - thetaM * (gEM + gL)) / thetaM := div_pos hmargin_pos ht0
  have hbr_pos : 0 < beta * r := mul_pos hbeta hr
  let need : ℝ := gS0 / ((gEM - thetaM * (gEM + gL)) / thetaM)
  obtain ⟨T, hT⟩ := exists_nat_gt (need / (beta * r))
  refine ⟨T, ?_⟩
  have h1 : need < (T : ℝ) * (beta * r) := (div_lt_iff₀ hbr_pos).mp hT
  have h1' : need < 1 + beta * (T : ℝ) * r := by linarith
  have hdenT_pos : 0 < 1 + beta * (T : ℝ) * r := by positivity
  have hgST_lt : gS0 / (1 + beta * (T : ℝ) * r) < (gEM - thetaM * (gEM + gL)) / thetaM := by
    rw [div_lt_iff₀ hdenT_pos]
    have hmul : ((gEM - thetaM * (gEM + gL)) / thetaM) * need <
        ((gEM - thetaM * (gEM + gL)) / thetaM) * (1 + beta * (T : ℝ) * r) :=
      mul_lt_mul_of_pos_left h1' hslack_pos
    have hsimp : ((gEM - thetaM * (gEM + gL)) / thetaM) * need = gS0 := by
      dsimp [need]
      field_simp [ne_of_gt hslack_pos]
    rw [hsimp] at hmul
    linarith
  have htot_pos : 0 < gEM + gS0 / (1 + beta * (T : ℝ) * r) + gL := by positivity
  rw [gt_iff_lt, lt_div_iff₀ htot_pos]
  have hmul2 : thetaM * (gS0 / (1 + beta * (T : ℝ) * r)) <
      thetaM * ((gEM - thetaM * (gEM + gL)) / thetaM) :=
    mul_lt_mul_of_pos_left hgST_lt ht0
  have hsimp2 : thetaM * ((gEM - thetaM * (gEM + gL)) / thetaM) = gEM - thetaM * (gEM + gL) := by
    field_simp [ne_of_gt ht0]
  rw [hsimp2] at hmul2
  linarith

/-- **Adversary (Static High Tonic Shunting Catatonia):**
If tonic motor shunting never relaxes ($\beta = 0$) and $g_{S,0} > g_{E,M}(\theta_M^{-1} - 1) - g_L$,
the motor equilibrium remains strictly trapped below $\theta_M$ at every tick $T \in \mathbb{N}$. -/
theorem static_high_tonic_shunting_traps_catatonia
    (gEM gL gS0 thetaM : ℝ)
    (_hE : 0 < gEM) (_hL : 0 < gL) (_hS0 : 0 < gS0) (_ht0 : 0 < thetaM)
    (htrap : gEM / (gEM + gS0 + gL) < thetaM) :
    ∀ T : ℕ, gEM / (gEM + gS0 / (1 + (0 : ℝ) * (T : ℝ)) + gL) < thetaM := by
  intro T
  simpa using htrap

/-! ## §5. ON/OFF Predictive-Cancellation Birth Isolation Boundary (`Probe 6A`) -/

/-- **ON/OFF Birth Isolation Phase Boundary:**
When existing charts cancel fraction $c \in (0, 1]$ of known cues and the NMDA birth threshold
$\theta \in (0, 1)$ satisfies $1 - c \le \theta < c$, uncanceled old-cue residue $(1 - c)$ produces
**exact `0`** Hebbian bleed into the newly recruited chart while the omitted-context OFF residual $c$
drives strictly positive binding. -/
theorem shunting_on_off_birth_cancellation_boundary
    (c theta : ℝ)
    (_hc0 : 0 < c) (_hc1 : c ≤ 1) (_ht0 : 0 < theta) (_ht1 : theta < 1)
    (hlo : 1 - c ≤ theta) (hhi : theta < c) :
    max ((1 - c) - theta) 0 = 0 ∧ 0 < max (c - theta) 0 := by
  constructor
  · exact max_eq_right (by linarith)
  · rw [max_eq_left (by linarith)]
    linarith

/-- **Adversary (Poor Cancellation Bleeds Old Cue Into New Chart):**
Whenever predictive cancellation falls below $1 - \theta$ (i.e. $1 - c > \theta$), uncanceled old-cue
residue leaks strictly positively into the newly recruited chart's receptive field. -/
theorem poor_cancellation_bleeds_old_cue_into_new_chart
    (c theta : ℝ) (hpoor : theta < 1 - c) :
    0 < max ((1 - c) - theta) 0 := by
  rw [max_eq_left (by linarith)]
  linarith

/-! ## §6. `PW1b` Open-Conductance Metabolic Burn Separation -/

/-- Exact `PW1b` open-conductance ion-pumping burn $p_{\text{open}} = g_E + g_I + g_S$. -/
def openConductanceBurn (gE gI gS : ℝ) : ℝ :=
  gE + gI + gS

/-- **Paralysis vs. Calm (`PW1b` Open-Conductance Separation):**
Equal opposing excitation and inhibition ($g_E = g_I = M > 0$) yields the exact same zero
membrane equilibrium ($v^* = 0$) as calm rest ($g_E = g_I = 0$), while burning strictly more
open synaptic conductance by $2M > 0$. -/
theorem opposingConductances_zeroNetEquilibrium_strictPositiveBurn
    (M gS gL : ℝ) (hM : 0 < M) (_hS : 0 ≤ gS) (_hL : 0 < gL) :
    shuntingEquilibrium M M gS gL = 0 ∧
    shuntingEquilibrium 0 0 gS gL = 0 ∧
    openConductanceBurn M M gS = openConductanceBurn 0 0 gS + 2 * M ∧
    openConductanceBurn 0 0 gS < openConductanceBurn M M gS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shuntingEquilibrium, shuntingTotalConductance]
  · simp [shuntingEquilibrium, shuntingTotalConductance]
  · simp [openConductanceBurn]; ring
  · simp [openConductanceBurn]; linarith

/-! ## §7. Suprathreshold PV+ `S`-Cell Winner-Take-Few Dynamics -/

/-- **Suprathreshold PV+ Zero-Back-Choking Isolated Winner (`O(1)` Independent of `K`):**
When lateral PV+ shunting is driven strictly by suprathreshold NMDA activity $\max(0, \phi - \theta)$
and winner $\phi_A^* = g_A / (g_A + g_L) > \theta$ supplies enough lateral shunting
$\beta(\phi_A^* - \theta) \ge g_B(\theta^{-1} - 1) - g_L$, the rival settles at $\phi_B^* \le \theta$,
contributing **exact `0`** back-shunt onto the winner so $\phi_A^*$ remains completely unchoked. -/
theorem suprathresholdPV_zeroBackChoking_isolatedWinner
    (gA gB gL theta beta : ℝ)
    (_hA : 0 < gA) (hB : 0 < gB) (hL : 0 < gL)
    (ht0 : 0 < theta) (_ht1 : theta < 1) (hbeta : 0 < beta)
    (hwin : theta < gA / (gA + gL))
    (hclamp : gB * (theta⁻¹ - 1) - gL ≤ beta * (gA / (gA + gL) - theta)) :
    let phiA := gA / (gA + gL)
    let phiB := gB / (gB + beta * (phiA - theta) + gL)
    phiB ≤ theta ∧
    max 0 (phiB - theta) = 0 ∧
    gA / (gA + beta * max 0 (phiB - theta) + gL) = phiA := by
  intro phiA phiB
  have hphiA_gt : theta < phiA := hwin
  have hshunt_pos : 0 < beta * (phiA - theta) := mul_pos hbeta (by linarith)
  have hdenB : 0 < gB + beta * (phiA - theta) + gL := by linarith
  have hphiB_le : phiB ≤ theta := by
    dsimp [phiB]
    rw [div_le_iff₀ hdenB]
    have hmul : theta * (gB * (theta⁻¹ - 1) - gL) ≤ theta * (beta * (phiA - theta)) :=
      mul_le_mul_of_nonneg_left hclamp (le_of_lt ht0)
    have hsimp : theta * (gB * (theta⁻¹ - 1) - gL) = gB - theta * gB - theta * gL := by
      field_simp [ne_of_gt ht0]
    rw [hsimp] at hmul
    linarith
  have hmax0 : max 0 (phiB - theta) = 0 := max_eq_left (by linarith)
  refine ⟨hphiB_le, hmax0, ?_⟩
  rw [hmax0]
  dsimp [phiA]
  ring_nf

/-- **Adversary (Subthreshold Linear PV+ Back-Choking):**
Without the suprathreshold $\max(0, \phi - \theta)$ gate, any positive rival activity $\phi_B > 0$
under linear PV+ shunting $\beta \phi_B > 0$ strictly depresses the winner below its isolated
equilibrium $g_A / (g_A + g_L)$. -/
theorem subthresholdPV_backChokes_isolatedWinner
    (gA gL beta phiB : ℝ)
    (hA : 0 < gA) (hL : 0 < gL) (hbeta : 0 < beta) (hphiB : 0 < phiB) :
    gA / (gA + beta * phiB + gL) < gA / (gA + gL) := by
  have hden1 : 0 < gA + gL := by linarith
  have hsh : 0 < beta * phiB := mul_pos hbeta hphiB
  exact div_lt_div_of_pos_left hA hden1 (by linarith)

/-- **Symmetric Tie Preservation Above NMDA Threshold:**
Whenever symmetric drive exceeds the NMDA threshold ($\theta < g / (g + g_L)$), any nonnegative
symmetric fixed point $\phi_{\text{sym}} = g / (g + \beta \max(0, \phi_{\text{sym}} - \theta) + g_L)$
satisfies $\theta < \phi_{\text{sym}}$ strictly, keeping `PW1b` conflict burn and deliberation alive. -/
theorem suprathresholdPV_symmetricTie_staysAboveThreshold
    (g gL theta beta phiSym : ℝ)
    (_hg : 0 < g) (_hL : 0 < gL)
    (_ht0 : 0 < theta) (_ht1 : theta < 1) (_hbeta : 0 ≤ beta) (_hphi0 : 0 ≤ phiSym)
    (hsupra : theta < g / (g + gL))
    (hfp : phiSym = g / (g + beta * max 0 (phiSym - theta) + gL)) :
    theta < phiSym := by
  by_contra hnot
  have hle : phiSym ≤ theta := not_lt.mp hnot
  have hmax0 : max 0 (phiSym - theta) = 0 := max_eq_left (by linarith)
  rw [hmax0] at hfp
  have hEq : phiSym = g / (g + gL) := by
    simpa [mul_zero, add_zero] using hfp
  linarith

/-- **Exact Pitchfork Symmetry-Breaking Threshold & Hysteresis Switch Bound:**
At a suprathreshold symmetric tie $\phi_{\text{sym}} > \theta$:
1. Lateral Jacobian sensitivity $\beta \phi_{\text{sym}} / (g + \beta(\phi_{\text{sym}} - \theta) + g_L)$
   exceeds $1$ if and only if $\beta > g / \phi_{\text{sym}}^2$ ($\beta_{\text{crit}} = g / \phi_{\text{sym}}^2$).
2. When an incumbent chart $B$ holds isolated activity $\phi_B > \theta$, any rival with drive
   $g_A \le \frac{\theta}{1 - \theta}(\beta(\phi_B - \theta) + g_L)$ remains clamped at $\phi_A \le \theta$. -/
theorem suprathresholdPV_pitchfork_and_hysteresisSwitchBound
    (g gL theta beta phiSym phiB : ℝ)
    (hg : 0 < g) (hL : 0 < gL)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hbeta : 0 < beta)
    (hphiSym_gt : theta < phiSym)
    (hfp : phiSym = g / (g + beta * (phiSym - theta) + gL))
    (hphiB_gt : theta < phiB) :
    (beta * phiSym / (g + beta * (phiSym - theta) + gL) > 1 ↔ g / (phiSym ^ 2) < beta) ∧
    (∀ gA : ℝ, 0 < gA →
      gA ≤ (theta / (1 - theta)) * (beta * (phiB - theta) + gL) →
      gA / (gA + beta * (phiB - theta) + gL) ≤ theta) := by
  have hphiSym_pos : 0 < phiSym := lt_trans ht0 hphiSym_gt
  have hphiSym_sq_pos : 0 < phiSym ^ 2 := sq_pos_of_pos hphiSym_pos
  have hD_pos : 0 < g + beta * (phiSym - theta) + gL := by
    have : 0 < beta * (phiSym - theta) := mul_pos hbeta (by linarith)
    linarith
  have hD_eq : phiSym * (g + beta * (phiSym - theta) + gL) = g := by
    have h1 := (eq_div_iff (ne_of_gt hD_pos)).mp hfp
    exact h1
  constructor
  · have hsens : beta * phiSym / (g + beta * (phiSym - theta) + gL) = beta * phiSym ^ 2 / g := by
      have hD_ne : g + beta * (phiSym - theta) + gL ≠ 0 := ne_of_gt hD_pos
      have hg_ne : g ≠ 0 := ne_of_gt hg
      rw [div_eq_div_iff hD_ne hg_ne]
      linear_combination -beta * phiSym * hD_eq
    rw [hsens, gt_iff_lt, one_lt_div hg, div_lt_iff₀ hphiSym_sq_pos]
  · intro gA hgA hbound
    have h1mt : 0 < 1 - theta := by linarith
    have hSB_pos : 0 < beta * (phiB - theta) + gL := by
      have : 0 < beta * (phiB - theta) := mul_pos hbeta (by linarith)
      linarith
    have hdenA : 0 < gA + beta * (phiB - theta) + gL := by linarith
    rw [div_le_iff₀ hdenA]
    have hmul : (1 - theta) * gA ≤ (1 - theta) * ((theta / (1 - theta)) * (beta * (phiB - theta) + gL)) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt h1mt)
    have hsimp : (1 - theta) * ((theta / (1 - theta)) * (beta * (phiB - theta) + gL)) =
        theta * (beta * (phiB - theta) + gL) := by
      field_simp [ne_of_gt h1mt]
    rw [hsimp] at hmul
    linarith

/-! ## §8. Half-Wave Dale TD Arbitrage vs. Pointwise Somatic `PL2+` -/

/-- **Adversary (Half-Wave Dale Rectification Breaks Scalar `PL2` Telescoping):**
On a zero-pay 2-step cycle $B \to A \to B$ with $V(B) = V_0 > 0$, $V(A) = 0$, and $\gamma \in (0, 1]$,
scalar TD satisfies strict `PL2` telescoping ($\delta_{\text{leave}} + \delta_{\text{return}} \le 0$),
yet half-wave Dale rectification $\max(0, \delta_{\text{leave}}) + \max(0, \delta_{\text{return}}) = \gamma V_0 > 0$
pumps unbounded positive excitatory credit $> M$ across finitely many alternating cycles. -/
theorem halfWaveDale_breaks_scalarPL2_telescoping
    (V0 gamma M : ℝ)
    (hV : 0 < V0) (hg0 : 0 < gamma) (hg1 : gamma ≤ 1) (_hM : 0 < M) :
    let dLeave := gamma * 0 - V0
    let dReturn := gamma * V0 - 0
    dLeave + dReturn ≤ 0 ∧
    max 0 dLeave + max 0 dReturn = gamma * V0 ∧
    0 < max 0 dLeave + max 0 dReturn ∧
    ∃ N : ℕ, (N : ℝ) * (max 0 dLeave + max 0 dReturn) > M := by
  intro dLeave dReturn
  have hgV_pos : 0 < gamma * V0 := mul_pos hg0 hV
  have htele : dLeave + dReturn ≤ 0 := by
    dsimp [dLeave, dReturn]
    nlinarith
  have hmaxL : max 0 dLeave = 0 := by
    dsimp [dLeave]
    exact max_eq_left (by linarith)
  have hmaxR : max 0 dReturn = gamma * V0 := by
    dsimp [dReturn]
    rw [sub_zero]
    exact max_eq_right (le_of_lt hgV_pos)
  have hsum : max 0 dLeave + max 0 dReturn = gamma * V0 := by
    rw [hmaxL, hmaxR, zero_add]
  refine ⟨htele, hsum, ?_, ?_⟩
  · rw [hsum]; exact hgV_pos
  · rw [hsum]
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (gamma * V0))
    refine ⟨N, ?_⟩
    have h1 : M < (N : ℝ) * (gamma * V0) := (div_lt_iff₀ hgV_pos).mp hN
    linarith

/-- **Pointwise Somatic Zero-Pay Immunity (`PL2+` Cure):**
When waking actor valence is pointwise somatic ($r_i = 0$ on every step of a zero-pay cycle)
with nonnegative deadzone $dz \ge 0$, both half-wave Dale channels vanish pointwise and sum to
exact `0` over every finite horizon $n \in \mathbb{N}$. -/
theorem pointwiseSomatic_zeroPay_zeroHalfWaveArbitrage
    (n : ℕ) (r : ℕ → ℝ) (dz : ℝ)
    (hdz : 0 ≤ dz) (hzero : ∀ i, i < n → r i = 0) :
    (∀ i, i < n → max 0 (r i - dz) = 0 ∧ max 0 (-r i - dz) = 0) ∧
    (∑ i ∈ Finset.range n, max 0 (r i - dz)) = 0 ∧
    (∑ i ∈ Finset.range n, max 0 (-r i - dz)) = 0 := by
  have hpt : ∀ i, i < n → max 0 (r i - dz) = 0 ∧ max 0 (-r i - dz) = 0 := by
    intro i hi
    rw [hzero i hi]
    exact ⟨max_eq_left (by linarith), max_eq_left (by linarith)⟩
  refine ⟨hpt, ?_, ?_⟩
  · exact Finset.sum_eq_zero (fun i hi => (hpt i (Finset.mem_range.mp hi)).1)
  · exact Finset.sum_eq_zero (fun i hi => (hpt i (Finset.mem_range.mp hi)).2)

/-- **Bellman-Extinction Half-Wave Transient Geometric Bound:**
Even under strict waking Bellman contraction $V_k = \gamma^{2k} V_0$ ($0 < \gamma < 1$, $V_0 > 0$),
the cumulative $N$-cycle half-wave positive credit equals $\gamma V_0 (1 - \gamma^{2N}) / (1 - \gamma^2)$
and remains strictly bounded above by $\gamma V_0 / (1 - \gamma^2)$. -/
theorem bellmanExtinction_halfWaveTransient_geometricBound
    (V0 gamma : ℝ) (N : ℕ)
    (hV : 0 < V0) (hg0 : 0 < gamma) (hg1 : gamma < 1) :
    (∑ k ∈ Finset.range N, gamma * ((gamma ^ 2) ^ k * V0)) =
      gamma * V0 * (1 - (gamma ^ 2) ^ N) / (1 - gamma ^ 2) ∧
    (∑ k ∈ Finset.range N, gamma * ((gamma ^ 2) ^ k * V0)) <
      gamma * V0 / (1 - gamma ^ 2) := by
  have hgsq_pos : 0 < gamma ^ 2 := sq_pos_of_pos hg0
  have hgsq_lt1 : gamma ^ 2 < 1 := by nlinarith
  have h1m_pos : 0 < 1 - gamma ^ 2 := by linarith
  have hgsq_ne : gamma ^ 2 ≠ 1 := ne_of_lt hgsq_lt1
  have hsum_eq : (∑ k ∈ Finset.range N, gamma * ((gamma ^ 2) ^ k * V0)) =
      gamma * V0 * (1 - (gamma ^ 2) ^ N) / (1 - gamma ^ 2) := by
    have hfac : (∑ k ∈ Finset.range N, gamma * ((gamma ^ 2) ^ k * V0)) =
        (gamma * V0) * ∑ k ∈ Finset.range N, (gamma ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hfac, geom_sum_eq hgsq_ne N]
    have hneg : gamma ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hgsq_ne
    have h1mne : 1 - gamma ^ 2 ≠ 0 := ne_of_gt h1m_pos
    field_simp [hneg, h1mne]
    ring
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq]
  have hpow_pos : 0 < (gamma ^ 2) ^ N := pow_pos hgsq_pos N
  have hgV_pos : 0 < gamma * V0 := mul_pos hg0 hV
  have hnum_lt : gamma * V0 * (1 - (gamma ^ 2) ^ N) < gamma * V0 := by nlinarith
  exact div_lt_div_of_pos_right hnum_lt h1m_pos

end Physis.Developmental
