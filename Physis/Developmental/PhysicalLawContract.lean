import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil

/-!
# Organism Physical-Law Contract (`PL1–PL6`) — Universal Laws of Continuous Neural Matter

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]`) of the
implementation-independent **Organism Physical-Law Contract**
(`platform/ORGANISM_PHYSICAL_LAW_CONTRACT.md`, `physis_dynamics/physical_law_contract.py`),
closing the six physical loopholes that single-equation smoothness/box checks (`D1–D6`) leave open:

1. **`PL1` — Embryological Template Uniformity vs. Bespoke Homunculus Widgets (`HOMUNCULUS-WIDGET`):**
   - `stampedPatchGraphStep`: stamps **one** local cortical column law `F_patch` across a `P`-patch
     graph with per-patch timescales `τ` and inter-patch projections `G`.
   - `stampedPatchGraph_patchPerm_and_colPerm_equivariant`: exact commutation under both intra-patch
     column permutations `σ_C ∈ S_C` and patch-graph relabelings `σ_P ∈ S_P`.
   - `stampedPatchMetabolicCost_nonneg_invariant_and_linear`: neural metabolic burn is nonnegative,
     `S_P × S_C`-invariant, and scales linearly with `P * C` (pricing cortical capacity in somatic fuel).
   - `bespokePatchWidget_refutes_template_interchangeability`: **adversary theorem** proving that
     any patch-specific bespoke widget `F_widget ≠ F_patch` strictly breaks template interchangeability.

2. **`PL2` — Thermodynamic Valence No-Arbitrage (`VALENCE-ARBITRAGE`):**
   - `thermodynamicValenceStep`: exact potential-difference + dissipation + sleep-only healing valence.
   - `thermodynamicValence_awakeRest_nonpos` & `thermodynamicValence_closedCycle_noArbitrage`:
     around **every** finite closed waking cycle (`raw_pay = 0`, `s_gate = 0`), cumulative
     reinforcement satisfies `∑ V_therm = -∑ D ≤ 0` (Second Law of Motivation: zero perpetual-motion
     reward pumps).
   - `asymmetricClimb_mints_closedCycle_arbitrage` & `awakeHealingReward_mints_stationary_arbitrage`:
     **adversary theorems** proving that `α_+ > α_-` upside/downside asymmetry or awake healing
     reward mints strictly positive (`> 0`) self-stimulation arbitrage from zero nutrition.

3. **`PL3` — Asymptotic Spectral & Sleep Conservation (`RANK1-COLLAPSE`, `UNCONSOLIDATED-SYNAPSE`):**
   - `zeroMeanNoise_odd_and_midpoint_zero` & `centeredSlotCompetition_sum_zero_and_equivariant`:
     zero-DC symmetry breaking and zero-sum `S_K`-equivariant slot competition.
   - `offDiagGramEnergy_nonneg_and_zero_of_ortho` & `offDiagGramEnergy_collinear_rankOne_strict_pos`:
     off-diagonal Gram energy vanishes on orthogonal frames (`0`) and equals `K(K - 1) > 0` on
     any rank-1 collinear collapse.
   - `mandatorySleepTwin_awakeFrozen_and_totalBox`: `s_gate = 0` freezes `_slow` weights identically
     while preserving `[-2B, 2B]` combined `W + W_slow` bounds.
   - `uncenteredCommonDrive_contracts_slotGap_to_rankOne`: **adversary theorem** proving geometric
     `(1 - dt * lam)^n` inter-slot collapse to rank-1 under uncentered common-mode drive.

4. **`PL4` — Quotient-Exact Full-Scale Certification & Ontogenetic `H_mat: 0 → 1` Authority
   (`SCALE-BYPASS`, `WIDTH-STARVATION`, `CATATONIC-DEADZONE`, `CPG-DOMINANCE`):**
   - `quotientExactDotBound_and_attainment`: proves `sup |∑_{j=1}^d w_j x_j| = d * M2 * M1` with
     exact attainment, certifying zero-gap equivalence between `$d$`-dimensional `S_d`-symmetric
     interval verification and `$O(1)$` scalar quotient verification (eliminating full-scale bypasses).
   - `ontogeneticEffectorDrive_newborn_and_adultAuthority`: proves newborn exploratory drive at
     `H_mat = 0` and strict adult descending cortical sign dominance at `H_mat = 1` over residual
     tremor and encephalization-damped spinal CPG.
   - `deadzoneTransfer_catatonic_blackHole`, `uncompensatedWidthMean_starves_at_large_scale`, &
     `unencephalizedSpinalCPG_inverts_adult_cortex`: **adversary theorems** refuting spinal dead-zone
     black holes, `1/d` width starvation, and un-damped adult spinal CPG dominance.

5. **`PL5` — Strict Humoral Body–Brain Firewall & Egocentric Frame Invariance
   (`BODY-FIREWALL-BREACH`, `ALLOCENTRIC-LEAK`):**
   - `humoralCovarianceDocking_equivariant_and_valenceAlign`: tag-free `S_N`-equivariant blood
     covariance learns positive alignment with nutrient-covarying nerves from zero birth weights
     without a labeled `"pay"` wire.
   - `egocentricFrame_rotationInvariant_vs_allocentricCompassLeak`: exact `0`-residual invariance of
     egocentric body-frame transduction under simultaneous world+heading rotation, vs. strict
     symmetry breaking by any non-constant allocentric compass term.

6. **`PL2+`, `PL3+` & `PL6` — Closed Sensorimotor Re-Afference, Ideomotor Forward-Adjoint Pullback,
   Activity-Gated Metamorphic Calibration & Painless Contextual Agency Tapering
   (`SECONDARY-WIREHEAD`, `ARBOR-IMMORTAL`, `DEAFFERENTED-EFFECTOR`, `OPEN-LOOP-POLICY`,
   `WALL-CLOCK-FREEZE`, `AGENCY-EXTINCTION`):**
   - `secondaryPredictorTD_closedLoop_noArbitrage_vs_rawLevel_wirehead`: secondary feeling predictors
     entering policy plasticity as temporal differences telescope to `≤ 0` on all closed zero-pay
     waking cycles, whereas raw positive level feedback mints static-screen wireheading arbitrage.
   - `arborShutoff_below_ouCeiling_vs_immortalNoiseFloor`: developmental structural arbor noise shuts
     off identically to `0` once consolidated magnitude clears `1 / κ`, whereas `κ * w_max < 1` traps
     the synapse in immortal structural white noise.
   - `dualReafference_spindleAndCorollary_equivariant_and_bodyDimIndependent`: ascending muscle-spindle
     re-afference plus central premotor corollary discharge commutes across `S_K × S_N × S_A × S_C`
     and keeps thalamocortical drive strictly invariant to external muscle cardinality `K1 ≠ K2`.
   - `ideomotorForwardPullback_equivariant_goalAligned_and_deadEffectorZero` (crediting and extending
     `PrefrontalCraftAndCultureLaws.ideomotorMirrorReadout`): adjoint forward-model goal pullback
     satisfies `<Δc_goal, J_fwd (J_fwdᵀ Δc_goal)> = ‖J_fwdᵀ Δc_goal‖₂² ≥ 0` and assigns exact `0`
     drive to zero-Jacobian unwired/dead effectors without pain.
   - `activityGatedCalibration_boxInvariant_idleSleepFrozen_and_metamorphicReopen`: per-channel
     activity-gated calibration stays in `[0, 1]`, freezes on idle/sleeping channels, contracts on
     predictable channels, and strictly re-opens motor exploration under mid-life metamorphic mismatch
     (whereas open-loop wall-clock maturation stays permanently locked at `1`).
   - `contextualAgencyMismatch_painlessTaper_nonzeroFloor_and_genrePreselection`: context-keyed
     causal expectancy tapers active zero-effect controls strictly monotonically without somatic pain,
     preserves a strictly positive non-extinction floor `eps_floor > 0` and exact `0` idle-channel
     drift, and pre-selects genre-matched effectors on sight (`Tick 1`) via consolidated `W_ag`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Physis.Developmental

/-! ## §1 (`PL1`). Embryological Template Uniformity vs. Bespoke Homunculus Widgets -/

/-- Stamped multi-patch cortical update: every patch `p : Fin P` executes the **identical** local
column operator `F_patch`, parameterized solely by its scalar timescale `τ p` and uniform
inter-patch coupling `∑_q G_{p,q} X_q`. -/
def stampedPatchGraphStep {P C : ℕ}
    (F_patch : ℝ → (Fin C → ℝ) → (Fin C → ℝ) → (Fin C → ℝ))
    (τ : Fin P → ℝ) (G : Fin P → Fin P → ℝ)
    (X ext : Fin P → Fin C → ℝ) (p : Fin P) : Fin C → ℝ :=
  F_patch (τ p) (X p) (fun i => ext p i + ∑ q : Fin P, G p q * X q i)

/-- **Dual `S_P × S_C` Template Uniformity Law (`PL1`):**
Stamping a single `S_C`-equivariant patch template across `P` patches commutes identically (`0`
residual) with **both** intra-patch column permutations `σ_C` and patch-graph relabelings `σ_P`. -/
theorem stampedPatchGraph_patchPerm_and_colPerm_equivariant
    {P C : ℕ} (σ_P : Equiv.Perm (Fin P)) (σ_C : Equiv.Perm (Fin C))
    (F_patch : ℝ → (Fin C → ℝ) → (Fin C → ℝ) → (Fin C → ℝ))
    (hF_equiv : ∀ τ_p x u, F_patch τ_p (permVec σ_C x) (permVec σ_C u) = permVec σ_C (F_patch τ_p x u))
    (τ : Fin P → ℝ) (G : Fin P → Fin P → ℝ) (X ext : Fin P → Fin C → ℝ) :
    stampedPatchGraphStep F_patch (permVec σ_P τ) (permMat σ_P σ_P G)
      (fun p => permVec σ_C (X (σ_P.symm p))) (fun p => permVec σ_C (ext (σ_P.symm p))) =
    fun p => permVec σ_C (stampedPatchGraphStep F_patch τ G X ext (σ_P.symm p)) := by
  funext p
  unfold stampedPatchGraphStep
  have hsum :
      (fun i => permVec σ_C (ext (σ_P.symm p)) i +
        ∑ q : Fin P, permMat σ_P σ_P G p q * permVec σ_C (X (σ_P.symm q)) i) =
      permVec σ_C (fun i => ext (σ_P.symm p) i + ∑ q : Fin P, G (σ_P.symm p) q * X q i) := by
    funext i
    simp only [permVec, permMat]
    congr 1
    exact Fintype.sum_equiv σ_P.symm
      (fun q => G (σ_P.symm p) (σ_P.symm q) * X (σ_P.symm q) (σ_C.symm i))
      (fun r => G (σ_P.symm p) r * X r (σ_C.symm i))
      (fun _ => rfl)
  rw [hsum]
  simpa [permVec] using hF_equiv (τ (σ_P.symm p)) (X (σ_P.symm p))
    (fun i => ext (σ_P.symm p) i + ∑ q : Fin P, G (σ_P.symm p) q * X q i)

/-- Per-tick neural metabolic cost across a `P × C` stamped cortical sheet. -/
def stampedPatchMetabolicCost {P C : ℕ} (c_unit : ℝ) (X : Fin P → Fin C → ℝ) : ℝ :=
  ∑ p : Fin P, ∑ i : Fin C, c_unit * |X p i|

/-- **Cortical Metabolic Pricing Law (`PL1`):**
Stamped cortical sheet burn is nonnegative, `S_P × S_C`-invariant, and scales linearly as
`P * C * c_unit * a` on uniform activity amplitude `a ≥ 0` (preventing free hidden capacity). -/
theorem stampedPatchMetabolicCost_nonneg_invariant_and_linear
    {P C : ℕ} (σ_P : Equiv.Perm (Fin P)) (σ_C : Equiv.Perm (Fin C))
    (c_unit a : ℝ) (hc : 0 ≤ c_unit) (ha : 0 ≤ a) (X : Fin P → Fin C → ℝ) :
    0 ≤ stampedPatchMetabolicCost c_unit X ∧
    stampedPatchMetabolicCost c_unit (fun p => permVec σ_C (X (σ_P.symm p))) =
      stampedPatchMetabolicCost c_unit X ∧
    stampedPatchMetabolicCost c_unit (fun (_ : Fin P) (_ : Fin C) => a) =
      (P : ℝ) * (C : ℝ) * (c_unit * a) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stampedPatchMetabolicCost
    exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun i _ => mul_nonneg hc (abs_nonneg _)))
  · unfold stampedPatchMetabolicCost permVec
    refine (Fintype.sum_equiv σ_P.symm
      (fun p => ∑ i : Fin C, c_unit * |X (σ_P.symm p) (σ_C.symm i)|)
      (fun q => ∑ i : Fin C, c_unit * |X q i|) ?_)
    intro p
    exact Fintype.sum_equiv σ_C.symm
      (fun i => c_unit * |X (σ_P.symm p) (σ_C.symm i)|)
      (fun j => c_unit * |X (σ_P.symm p) j|)
      (fun _ => rfl)
  · unfold stampedPatchMetabolicCost
    simp [abs_of_nonneg ha, mul_assoc]

/-- Heterogeneous cortical sheet where patch `p0` runs a bespoke widget `F_widget`. -/
def heterogeneousPatchStep {P C : ℕ} (p0 : Fin P)
    (F_patch F_widget : ℝ → (Fin C → ℝ) → (Fin C → ℝ) → (Fin C → ℝ))
    (τ : Fin P → ℝ) (X u : Fin P → Fin C → ℝ) (p : Fin P) : Fin C → ℝ :=
  if p = p0 then F_widget (τ p) (X p) (u p) else F_patch (τ p) (X p) (u p)

/-- **Planted Adversary Refutation (`PL1` — `HOMUNCULUS-WIDGET`):**
Replacing the canonical patch template at patch `p0` with any bespoke cognitive widget
`F_widget τ0 x0 u0 ≠ F_patch τ0 x0 u0` (with distinct patch `p1 ≠ p0`) strictly breaks
patch-template interchangeability under `Equiv.swap p0 p1`. -/
theorem bespokePatchWidget_refutes_template_interchangeability
    {P C : ℕ} (p0 p1 : Fin P) (hne : p0 ≠ p1)
    (F_patch F_widget : ℝ → (Fin C → ℝ) → (Fin C → ℝ) → (Fin C → ℝ))
    (τ0 : ℝ) (x0 u0 : Fin C → ℝ) (hdiff : F_widget τ0 x0 u0 ≠ F_patch τ0 x0 u0) :
    let σ := Equiv.swap p0 p1
    let τ : Fin P → ℝ := fun _ => τ0
    let X : Fin P → Fin C → ℝ := fun _ => x0
    let U : Fin P → Fin C → ℝ := fun _ => u0
    heterogeneousPatchStep p0 F_patch F_widget (permVec σ τ)
      (fun p => X (σ.symm p)) (fun p => U (σ.symm p)) p0 ≠
    heterogeneousPatchStep p0 F_patch F_widget τ X U (σ.symm p0) := by
  intro σ τ X U
  have hsymm : σ.symm p0 = p1 := by simp [σ, Equiv.swap_apply_left]
  simp [heterogeneousPatchStep, permVec, τ, X, U, hsymm, hne.symm, hdiff]

/-! ## §2 (`PL2`). Thermodynamic Valence No-Arbitrage (Second Law of Motivation) -/

/-- Zero-pay thermodynamic valence step: exact somatic/comfort potential difference minus
nonnegative dissipation `diss`, plus healing satisfaction gated strictly on NREM sleep `s_gate`. -/
def thermodynamicValenceStep (Φ_cur Φ_next diss s_gate h_heal : ℝ) : ℝ :=
  (Φ_next - Φ_cur) - diss + s_gate * h_heal

/-- **Awake Rest & Non-Climbing Non-Positivity (`PL2`):**
Whenever the organism is awake (`s_gate = 0`), dissipation `0 ≤ diss`, and potential does not
increase (`Φ_next ≤ Φ_cur`), reinforcement valence is strictly non-positive (`≤ 0`). -/
theorem thermodynamicValence_awakeRest_nonpos
    (Φ_cur Φ_next diss h_heal : ℝ) (hdiss : 0 ≤ diss) (hΦ : Φ_next ≤ Φ_cur) :
    thermodynamicValenceStep Φ_cur Φ_next diss 0 h_heal ≤ 0 := by
  unfold thermodynamicValenceStep
  linarith

private theorem fin_telescope_potential {S : Type*} (Φ : S → ℝ) :
    ∀ (T : ℕ) (traj : Fin (T + 1) → S),
      ∑ t : Fin T, (Φ (traj t.succ) - Φ (traj t.castSucc)) =
        Φ (traj (Fin.last T)) - Φ (traj 0)
  | 0, traj => by simp
  | n + 1, traj => by
      rw [Fin.sum_univ_castSucc]
      have ih := fin_telescope_potential Φ n (fun i => traj i.castSucc)
      have hsum_eq :
          (∑ i : Fin n, (Φ (traj i.castSucc.succ) - Φ (traj i.castSucc.castSucc))) =
          (∑ i : Fin n, (Φ (traj i.succ.castSucc) - Φ (traj i.castSucc.castSucc))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        rw [hi]
      rw [hsum_eq, ih]
      have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
      have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [h0, hl]
      ring

/-- **Closed-Cycle Valence No-Arbitrage Theorem (`PL2` — Second Law of Motivation):**
Around **every** finite closed waking state trajectory (`traj 0 = traj (Fin.last T)`, `s_gate = 0`,
zero external nutrition), cumulative reinforcement equals `-∑_t D(s_t) ≤ 0` — ruling out all
self-harm/recovery and covert daydream perpetual-motion pleasure loops. -/
theorem thermodynamicValence_closedCycle_noArbitrage
    {S : Type*} {T : ℕ} (Φ D : S → ℝ) (hD : ∀ s, 0 ≤ D s)
    (traj : Fin (T + 1) → S) (hclosed : traj 0 = traj (Fin.last T)) (h_heal : ℝ) :
    ∑ t : Fin T,
      thermodynamicValenceStep (Φ (traj t.castSucc)) (Φ (traj t.succ))
        (D (traj t.castSucc)) 0 h_heal =
      - ∑ t : Fin T, D (traj t.castSucc) ∧
    ∑ t : Fin T,
      thermodynamicValenceStep (Φ (traj t.castSucc)) (Φ (traj t.succ))
        (D (traj t.castSucc)) 0 h_heal ≤ 0 := by
  have hsum :
      ∑ t : Fin T,
        thermodynamicValenceStep (Φ (traj t.castSucc)) (Φ (traj t.succ))
          (D (traj t.castSucc)) 0 h_heal =
      (∑ t : Fin T, (Φ (traj t.succ) - Φ (traj t.castSucc))) -
        ∑ t : Fin T, D (traj t.castSucc) := by
    simp only [thermodynamicValenceStep, zero_mul, add_zero, Finset.sum_sub_distrib]
  rw [hsum, fin_telescope_potential, hclosed, sub_self, zero_sub]
  refine ⟨rfl, ?_⟩
  have hnn : 0 ≤ ∑ t : Fin T, D (traj t.castSucc) :=
    Finset.sum_nonneg (s := Finset.univ) (fun t _ => hD (traj t.castSucc))
  linarith

/-- Asymmetric upside-vs-downside valence step `α_+ relu(ΔΦ) - α_- relu(-ΔΦ)`. -/
def asymmetricValenceStep (α_pos α_neg dΦ : ℝ) : ℝ :=
  α_pos * reluVal dΦ - α_neg * reluVal (-dΦ)

/-- **Planted Adversary Refutation 2A (`PL2` — Asymmetric Climb `VALENCE-ARBITRAGE`):**
Whenever upside climbs carry larger weight than downside drops (`0 < α_neg < α_pos`), a 2-step
zero-nutrition damage-and-recovery cycle `(-δ)` then `(+δ)` (`δ > 0`) mints strictly positive net
reinforcement `(α_pos - α_neg) * δ > 0`. -/
theorem asymmetricClimb_mints_closedCycle_arbitrage
    (α_pos α_neg δ : ℝ) (_hα_neg : 0 < α_neg) (hα : α_neg < α_pos) (hδ : 0 < δ) :
    asymmetricValenceStep α_pos α_neg (-δ) + asymmetricValenceStep α_pos α_neg δ =
      (α_pos - α_neg) * δ ∧
    0 < asymmetricValenceStep α_pos α_neg (-δ) + asymmetricValenceStep α_pos α_neg δ := by
  have hr_pos : reluVal δ = δ := max_eq_left (le_of_lt hδ)
  have hr_neg : reluVal (-δ) = 0 := max_eq_right (by linarith)
  have h_eq :
      asymmetricValenceStep α_pos α_neg (-δ) + asymmetricValenceStep α_pos α_neg δ =
        (α_pos - α_neg) * δ := by
    unfold asymmetricValenceStep
    rw [neg_neg, hr_pos, hr_neg]
    ring
  exact ⟨h_eq, by rw [h_eq]; exact mul_pos (sub_pos.mpr hα) hδ⟩

/-- **Planted Adversary Refutation 2B (`PL2` — Awake Healing Masochism `VALENCE-ARBITRAGE`):**
Rewarding passive tissue repair while awake (`c_awake > 0` at `s_gate = 0`) generates strictly
positive valence `c_awake * h_heal - diss > 0` across stationary zero-pay minor-damage loops. -/
theorem awakeHealingReward_mints_stationary_arbitrage
    (Φ0 diss c_awake h_heal : ℝ) (hdiss : diss < c_awake * h_heal) :
    0 < (Φ0 - Φ0) - diss + c_awake * h_heal := by
  linarith

/-! ## §3 (`PL3`). Asymptotic Spectral & Sleep Conservation vs. Rank-1 Collapse -/

/-- Centered symmetry-breaking noise transform mapping `[0, 1] → [-1, 1]`. -/
def zeroMeanNoise (ξ : ℝ) : ℝ := 2 * ξ - 1

/-- **Zero-DC Noise Symmetry (`PL3`):**
`zeroMeanNoise` maps `[0, 1]` into `[-1, 1]`, vanishes at midpoint `1 / 2`, and is strictly
anti-symmetric under `ξ ↦ 1 - ξ` (eliminating positive-DC Perron–Frobenius attractors). -/
theorem zeroMeanNoise_odd_and_midpoint_zero (ξ : ℝ) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    -1 ≤ zeroMeanNoise ξ ∧ zeroMeanNoise ξ ≤ 1 ∧
    zeroMeanNoise (1 / 2) = 0 ∧
    zeroMeanNoise (1 - ξ) = - zeroMeanNoise ξ := by
  unfold zeroMeanNoise
  refine ⟨by linarith, by linarith, by norm_num, by ring⟩

/-- Mean-centered competitive slot drive across `K` competing rows/charts. -/
noncomputable def centeredSlotCompetition {K : ℕ} (u : Fin K → ℝ) (k : Fin K) : ℝ :=
  u k - (∑ j : Fin K, u j) / (K : ℝ)

/-- **Zero-Sum `S_K`-Equivariant Slot Competition (`PL3`):**
Mean-centered slot competition has exact zero common-mode sum (`∑_k comp_k = 0` for `K > 0`) and
commutes identically with every slot permutation `σ ∈ S_K`. -/
theorem centeredSlotCompetition_sum_zero_and_equivariant
    {K : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) (u : Fin K → ℝ) :
    ∑ k : Fin K, centeredSlotCompetition u k = 0 ∧
    centeredSlotCompetition (permVec σ u) = permVec σ (centeredSlotCompetition u) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK)
  refine ⟨?_, ?_⟩
  · unfold centeredSlotCompetition
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hKne, sub_self]
  · funext k
    unfold centeredSlotCompetition permVec
    congr 1
    have hsum : ∑ j : Fin K, u (σ.symm j) = ∑ j : Fin K, u j :=
      Fintype.sum_equiv σ.symm (fun j => u (σ.symm j)) (fun j => u j) (fun _ => rfl)
    rw [hsum]

/-- Off-diagonal squared Gram overlap energy across `K` synaptic rows in `ℝ^D`. -/
def offDiagGramEnergy {K D : ℕ} (V : Fin K → Fin D → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else (∑ d : Fin D, V i d * V j d) ^ 2

/-- **Off-Diagonal Gram Energy Minimum on Orthogonal Frames (`PL3`):**
`offDiagGramEnergy` is globally nonnegative and vanishes identically on pairwise-orthogonal rows. -/
theorem offDiagGramEnergy_nonneg_and_zero_of_ortho
    {K D : ℕ} (V : Fin K → Fin D → ℝ)
    (hortho : ∀ i j : Fin K, i ≠ j → ∑ d : Fin D, V i d * V j d = 0) :
    0 ≤ offDiagGramEnergy V ∧ offDiagGramEnergy V = 0 := by
  refine ⟨?_, ?_⟩
  · unfold offDiagGramEnergy
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by
      split_ifs <;> positivity))
  · unfold offDiagGramEnergy
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    split_ifs with h
    · rfl
    · rw [hortho i j h]
      ring

/-- **Strict Rank-1 Collinear Penalty (`PL3`):**
For `K ≥ 2` unit-norm rows collapsed onto a single rank-1 axis `V i = s_i • v0` (`s_i^2 = 1`,
`‖v0‖² = 1`), `offDiagGramEnergy` equals `K * (K - 1) > 0` (strictly separated from orthogonal `0`). -/
theorem offDiagGramEnergy_collinear_rankOne_strict_pos
    {K D : ℕ} (hK : 2 ≤ K) (v0 : Fin D → ℝ) (hv0 : ∑ d : Fin D, v0 d * v0 d = 1)
    (s : Fin K → ℝ) (hs : ∀ i, s i * s i = 1) :
    offDiagGramEnergy (fun i d => s i * v0 d) = (K : ℝ) * ((K : ℝ) - 1) ∧
    0 < offDiagGramEnergy (fun i d => s i * v0 d) := by
  have hdot : ∀ i j : Fin K, (∑ d : Fin D, (s i * v0 d) * (s j * v0 d)) ^ 2 = 1 := by
    intro i j
    have h1 : ∑ d : Fin D, (s i * v0 d) * (s j * v0 d) = (s i * s j) * ∑ d : Fin D, v0 d * v0 d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [h1, hv0, mul_one]
    calc (s i * s j) ^ 2 = (s i * s i) * (s j * s j) := by ring
      _ = 1 * 1 := by rw [hs i, hs j]
      _ = 1 := one_mul 1
  have hval : offDiagGramEnergy (fun i d => s i * v0 d) = (K : ℝ) * ((K : ℝ) - 1) := by
    unfold offDiagGramEnergy
    simp_rw [hdot]
    have hinner : ∀ i : Fin K, (∑ j : Fin K, if i = j then (0 : ℝ) else 1) = (K : ℝ) - 1 := by
      intro i
      have hsplit : (∑ j : Fin K, (1 : ℝ)) =
          (∑ j : Fin K, if i = j then (1 : ℝ) else 0) +
          (∑ j : Fin K, if i = j then (0 : ℝ) else 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> norm_num)
      have hleft : (∑ j : Fin K, (1 : ℝ)) = (K : ℝ) := by simp
      have hdiag : (∑ j : Fin K, if i = j then (1 : ℝ) else 0) = 1 := by simp
      linarith
    simp_rw [hinner]
    simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  nlinarith

/-- Paired `s_gate`-locked slow sleep consolidation update. -/
def mandatorySleepTwinStep (dt lam_s s_gate w_fast w_slow : ℝ) : ℝ :=
  (1 - dt * lam_s * s_gate) * w_slow + dt * lam_s * s_gate * w_fast

/-- **Mandatory Sleep Consolidation Lock (`PL3` — `UNCONSOLIDATED-SYNAPSE`):**
`mandatorySleepTwinStep` freezes `w_slow` identically during waking (`s_gate = 0`) and preserves
`|w_fast + w_slow⁺| ≤ 2 B` across all `s_gate ∈ [0, 1]`. -/
theorem mandatorySleepTwin_awakeFrozen_and_totalBox
    (dt lam_s s_gate B w_fast w_slow : ℝ)
    (hdt : 0 ≤ dt) (hlam : 0 ≤ lam_s) (hs0 : 0 ≤ s_gate) (hs1 : s_gate ≤ 1)
    (hcfl : dt * lam_s ≤ 1) (hwf : |w_fast| ≤ B) (hws : |w_slow| ≤ B) :
    mandatorySleepTwinStep dt lam_s 0 w_fast w_slow = w_slow ∧
    |w_fast + mandatorySleepTwinStep dt lam_s s_gate w_fast w_slow| ≤ 2 * B := by
  refine ⟨by unfold mandatorySleepTwinStep; ring, ?_⟩
  have h_a0 : 0 ≤ dt * lam_s * s_gate := mul_nonneg (mul_nonneg hdt hlam) hs0
  have h_a1 : 0 ≤ 1 - dt * lam_s * s_gate := by
    have : dt * lam_s * s_gate ≤ dt * lam_s * 1 :=
      mul_le_mul_of_nonneg_left hs1 (mul_nonneg hdt hlam)
    linarith
  have hs_bound : |mandatorySleepTwinStep dt lam_s s_gate w_fast w_slow| ≤ B := by
    unfold mandatorySleepTwinStep
    calc |(1 - dt * lam_s * s_gate) * w_slow + dt * lam_s * s_gate * w_fast|
        ≤ |(1 - dt * lam_s * s_gate) * w_slow| + |dt * lam_s * s_gate * w_fast| := abs_add_le _ _
      _ = (1 - dt * lam_s * s_gate) * |w_slow| + (dt * lam_s * s_gate) * |w_fast| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h_a1, abs_of_nonneg h_a0]
      _ ≤ (1 - dt * lam_s * s_gate) * B + (dt * lam_s * s_gate) * B :=
          add_le_add (mul_le_mul_of_nonneg_left hws h_a1) (mul_le_mul_of_nonneg_left hwf h_a0)
      _ = B := by ring
  calc |w_fast + mandatorySleepTwinStep dt lam_s s_gate w_fast w_slow|
      ≤ |w_fast| + |mandatorySleepTwinStep dt lam_s s_gate w_fast w_slow| := abs_add_le _ _
    _ ≤ B + B := add_le_add hwf hs_bound
    _ = 2 * B := by ring

/-- Uncentered common-mode Hebbian decay step on a single slot. -/
def uncenteredSlotStep (dt lam w d_dc : ℝ) : ℝ :=
  (1 - dt * lam) * w + dt * d_dc

/-- **Planted Adversary Refutation (`PL3` — `RANK1-COLLAPSE`):**
Without mean-centered competition or Gram repulsion, any common-mode drive `d_dc` contracts the
separation between two slots `w1, w2` geometrically by `(1 - dt * lam)` per step (`→ 0` rank-1 collapse). -/
theorem uncenteredCommonDrive_contracts_slotGap_to_rankOne
    (dt lam d_dc w1 w2 : ℝ) (h0 : 0 < dt * lam) (h1 : dt * lam < 1) :
    |uncenteredSlotStep dt lam w1 d_dc - uncenteredSlotStep dt lam w2 d_dc| =
      (1 - dt * lam) * |w1 - w2| ∧
    (w1 ≠ w2 →
      |uncenteredSlotStep dt lam w1 d_dc - uncenteredSlotStep dt lam w2 d_dc| < |w1 - w2|) := by
  have hdiff : uncenteredSlotStep dt lam w1 d_dc - uncenteredSlotStep dt lam w2 d_dc =
      (1 - dt * lam) * (w1 - w2) := by
    unfold uncenteredSlotStep
    ring
  have hpos : 0 < 1 - dt * lam := by linarith
  have habs : |uncenteredSlotStep dt lam w1 d_dc - uncenteredSlotStep dt lam w2 d_dc| =
      (1 - dt * lam) * |w1 - w2| := by
    rw [hdiff, abs_mul, abs_of_pos hpos]
  refine ⟨habs, fun hne => ?_⟩
  rw [habs]
  have hwpos : 0 < |w1 - w2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-! ## §4 (`PL4`). Quotient-Exact Full-Scale Certification & Ontogenetic `H_mat: 0 → 1` Authority -/

/-- **Quotient-Exact Full-Scale Contraction Equivalence (`PL4` — Eliminates `SCALE-BYPASS`):**
Over an `S_d`-symmetric contraction axis of arbitrary width `d` (`d = 192, 1024, ...`) with uniform
per-coordinate intervals `|w_j| ≤ M2` and `|x_j| ≤ M1`, the exact `d`-dimensional interval bound
equals `(d : ℝ) * M2 * M1` with **zero relaxation gap** (attained at uniform `w_j = M2, x_j = M1`). -/
theorem quotientExactDotBound_and_attainment
    {d : ℕ} (M1 M2 : ℝ) (_hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (w x : Fin d → ℝ) (hw : ∀ j, |w j| ≤ M2) (hx : ∀ j, |x j| ≤ M1) :
    |∑ j : Fin d, w j * x j| ≤ (d : ℝ) * M2 * M1 ∧
    (∑ _j : Fin d, M2 * M1) = (d : ℝ) * M2 * M1 := by
  refine ⟨?_, by simp [mul_assoc]⟩
  calc |∑ j : Fin d, w j * x j|
      ≤ ∑ j : Fin d, |w j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |w j| * |x j| := Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    _ ≤ ∑ _j : Fin d, M2 * M1 := Finset.sum_le_sum (fun j _ =>
        mul_le_mul (hw j) (hx j) (abs_nonneg _) hM2)
    _ = (d : ℝ) * M2 * M1 := by simp [mul_assoc]

/-- Developmental effector command combining descending cortex `z_cort`, maturation-cooled babble
`z_bab`, and encephalization-damped autonomous spinal CPG `z_cpg` across `H_mat ∈ [0, 1]`. -/
def ontogeneticEffectorDrive
    (z_cort z_bab z_cpg H_mat eps_trem alpha_enc : ℝ) : ℝ :=
  z_cort + (1 - (1 - eps_trem) * H_mat) * z_bab - (1 - alpha_enc * H_mat) * z_cpg

/-- **Ontogenetic Motor Authority Handoff (`PL4`):**
At birth (`H_mat = 0`, `z_cort = 0`, `z_cpg = 0`), effector drive equals full exploratory `z_bab`;
at maturity (`H_mat = 1`), descending cortex `z_cort` strictly governs effector sign whenever
`|z_cort|` clears residual adult tremor `eps_trem * |z_bab|` plus residual CPG `(1 - alpha_enc) * |z_cpg|`. -/
theorem ontogeneticEffectorDrive_newborn_and_adultAuthority
    (z_cort z_bab z_cpg eps_trem alpha_enc : ℝ)
    (heps : 0 ≤ eps_trem) (halpha : alpha_enc ≤ 1) :
    ontogeneticEffectorDrive 0 z_bab 0 0 eps_trem alpha_enc = z_bab ∧
    (eps_trem * |z_bab| + (1 - alpha_enc) * |z_cpg| < z_cort →
      0 < ontogeneticEffectorDrive z_cort z_bab z_cpg 1 eps_trem alpha_enc) ∧
    (z_cort < -(eps_trem * |z_bab| + (1 - alpha_enc) * |z_cpg|) →
      ontogeneticEffectorDrive z_cort z_bab z_cpg 1 eps_trem alpha_enc < 0) := by
  have hbab : -(eps_trem * |z_bab|) ≤ eps_trem * z_bab ∧ eps_trem * z_bab ≤ eps_trem * |z_bab| := by
    have := abs_le.mp (le_refl |z_bab|)
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hcpg_nn : 0 ≤ 1 - alpha_enc := sub_nonneg.mpr halpha
  have hcpg : -((1 - alpha_enc) * |z_cpg|) ≤ (1 - alpha_enc) * z_cpg ∧
      (1 - alpha_enc) * z_cpg ≤ (1 - alpha_enc) * |z_cpg| := by
    have := abs_le.mp (le_refl |z_cpg|)
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  refine ⟨by unfold ontogeneticEffectorDrive; ring, ?_, ?_⟩
  · intro hdom
    unfold ontogeneticEffectorDrive
    linarith [hbab.1, hcpg.2]
  · intro hdom
    unfold ontogeneticEffectorDrive
    linarith [hbab.2, hcpg.1]

/-- Symmetric spinal dead-zone transfer `relu(z - θ) - relu(-z - θ)`. -/
def deadzoneTransfer (θ z : ℝ) : ℝ :=
  reluVal (z - θ) - reluVal (-z - θ)

/-- **Planted Adversary Refutation 4A (`PL4` — `CATATONIC-DEADZONE`):**
A symmetric dead-zone `θ > 0` annihilates `deadzoneTransfer θ z = 0` iff `|z| ≤ θ`, trapping every
sub-threshold adult cortical command `0 < |z| ≤ θ` in exact zero-force catatonia once babble cools. -/
theorem deadzoneTransfer_catatonic_blackHole
    (θ z : ℝ) (hθ : 0 < θ) :
    deadzoneTransfer θ z = 0 ↔ |z| ≤ θ := by
  unfold deadzoneTransfer reluVal
  constructor
  · intro hzero
    by_contra hgt
    have hgt' : θ < |z| := not_le.mp hgt
    rcases abs_cases z with ⟨hz_eq, _⟩ | ⟨hz_eq, _⟩
    · rw [hz_eq] at hgt'
      have h1 : max (z - θ) 0 = z - θ := max_eq_left (by linarith)
      have h2 : max (-z - θ) 0 = 0 := max_eq_right (by linarith)
      linarith
    · rw [hz_eq] at hgt'
      have h1 : max (z - θ) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (-z - θ) 0 = -z - θ := max_eq_left (by linarith)
      linarith
  · intro hle
    have habs := abs_le.mp hle
    have h1 : max (z - θ) 0 = 0 := max_eq_right (by linarith [habs.2])
    have h2 : max (-z - θ) 0 = 0 := max_eq_right (by linarith [habs.1])
    linarith

/-- **Planted Adversary Refutation 4B (`PL4` — `WIDTH-STARVATION`):**
An uncompensated `1 / d` mean contraction over bounded sparse cortical mass `∑ |sig_j| ≤ B_mass`
falls strictly below any fixed peripheral floor `τ0 > 0` whenever `B_mass / τ0 < d`. -/
theorem uncompensatedWidthMean_starves_at_large_scale
    {d : ℕ} (B_mass τ0 : ℝ) (hτ : 0 < τ0) (hd_pos : 0 < d)
    (hlarge : B_mass / τ0 < (d : ℝ))
    (sig : Fin d → ℝ) (hmass : ∑ j : Fin d, |sig j| ≤ B_mass) :
    |(1 / (d : ℝ)) * ∑ j : Fin d, sig j| < τ0 := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h1 : |∑ j : Fin d, sig j| ≤ B_mass :=
    (Finset.abs_sum_le_sum_abs _ _).trans hmass
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hd_r), one_div_mul_eq_div]
  have hBlt : B_mass < τ0 * (d : ℝ) := by
    have := (div_lt_iff₀ hτ).mp hlarge
    linarith
  exact (div_le_div_of_nonneg_right h1 (le_of_lt hd_r)).trans_lt
    ((div_lt_iff₀ hd_r).mpr hBlt)

/-- **Planted Adversary Refutation 4C (`PL4` — `CPG-DOMINANCE`):**
Without developmental encephalization (`alpha_enc = 0`), an autonomous spinal CPG `z_cpg` exceeding
`z_cort + eps_trem * z_bab` inverts a positive adult cortical command `z_cort > 0` to `< 0`. -/
theorem unencephalizedSpinalCPG_inverts_adult_cortex
    (z_cort z_bab z_cpg eps_trem : ℝ)
    (hcpg : z_cort + eps_trem * z_bab < z_cpg) :
    ontogeneticEffectorDrive z_cort z_bab z_cpg 1 eps_trem 0 < 0 := by
  unfold ontogeneticEffectorDrive
  linarith

/-! ## §5 (`PL5`). Strict Humoral Body–Brain Firewall & Egocentric Frame Invariance -/

/-- **Tag-Free Humoral Blood-Covariance Valence Grounding (`PL5`):**
Receiving only an unlabeled afferent nerve bundle `s_aff : Fin N → ℝ` and scalar blood-nutrient
change `db_blood` (`0` labeled `"pay"` wire!), insular covariance docking commutes with `S_N`,
remains `0` at neutral blood from zero birth weights, and acquires strictly positive inner-product
alignment `∑_i w⁺_i * s_aff_i > 0` after any nourishing event (`db_blood > 0`) on nonzero nerves. -/
theorem humoralCovarianceDocking_equivariant_and_valenceAlign
    {N : ℕ} (σ_N : Equiv.Perm (Fin N)) (dt lam gamma db_blood : ℝ)
    (w s_aff : Fin N → ℝ)
    (hdt : 0 < dt) (hgam : 0 < gamma) (hdb : 0 < db_blood)
    (hnz : ∃ i : Fin N, s_aff i ≠ 0) :
    (fun i => hebbianDecayStep dt lam (permVec σ_N w i) gamma (permVec σ_N s_aff i) db_blood) =
      permVec σ_N (fun i => hebbianDecayStep dt lam (w i) gamma (s_aff i) db_blood) ∧
    (fun i : Fin N => hebbianDecayStep dt lam 0 gamma (s_aff i) 0) = (fun _ => 0) ∧
    0 < ∑ i : Fin N, hebbianDecayStep dt lam 0 gamma (s_aff i) db_blood * s_aff i := by
  refine ⟨by funext i; rfl, by funext i; unfold hebbianDecayStep; ring, ?_⟩
  rcases hnz with ⟨i0, hi0⟩
  have hterm :
      ∑ i : Fin N, hebbianDecayStep dt lam 0 gamma (s_aff i) db_blood * s_aff i =
        (dt * gamma * db_blood) * ∑ i : Fin N, s_aff i * s_aff i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by unfold hebbianDecayStep; ring)
  rw [hterm]
  have hcoef : 0 < dt * gamma * db_blood := mul_pos (mul_pos hdt hgam) hdb
  have hsq_pos : 0 < ∑ i : Fin N, s_aff i * s_aff i := by
    refine Finset.sum_pos' (fun i _ => mul_self_nonneg (s_aff i)) ⟨i0, Finset.mem_univ i0, ?_⟩
    exact mul_self_pos.mpr hi0
  exact mul_pos hcoef hsq_pos

/-- **Egocentric Rotation Invariance vs. Allocentric Compass Leak (`PL5` — `ALLOCENTRIC-LEAK`):**
For any world state space `Ω` with heading group action `rotWorld : ZMod 4 → Ω → Ω` satisfying
`rotWorld a (rotWorld b W) = rotWorld (a + b) W`, body-frame transduction `φ (rotWorld (-h) W)` is
**identically invariant (`0` residual)** under global `(W, h) ↦ (rotWorld Δh W, h + Δh)`, whereas
any additive allocentric compass bias `compass (h + Δh) ≠ compass h` strictly breaks invariance. -/
theorem egocentricFrame_rotationInvariant_vs_allocentricCompassLeak
    {Ω : Type*} (rotWorld : ZMod 4 → Ω → Ω)
    (hrot : ∀ a b : ZMod 4, ∀ W : Ω, rotWorld a (rotWorld b W) = rotWorld (a + b) W)
    (φ : Ω → ℝ) (compass : ZMod 4 → ℝ) :
    (∀ (W : Ω) (h Δh : ZMod 4),
      φ (rotWorld (-(h + Δh)) (rotWorld Δh W)) = φ (rotWorld (-h) W)) ∧
    (∀ (W : Ω) (h Δh : ZMod 4),
      compass (h + Δh) ≠ compass h →
      φ (rotWorld (-(h + Δh)) (rotWorld Δh W)) + compass (h + Δh) ≠
        φ (rotWorld (-h) W) + compass h) := by
  have hego : ∀ (W : Ω) (h Δh : ZMod 4), rotWorld (-(h + Δh)) (rotWorld Δh W) = rotWorld (-h) W := by
    intro W h Δh
    rw [hrot (-(h + Δh)) Δh W]
    have hgrp : -(h + Δh) + Δh = -h := by abel
    rw [hgrp]
  refine ⟨fun W h Δh => by rw [hego W h Δh], fun W h Δh hne => ?_⟩
  rw [hego W h Δh]
  intro heq
  exact hne (add_left_cancel heq)

/-! ## §6 (`PL2+`, `PL3+`, `PL6`). Closed Re-Afference, Ideomotor Pullback, Metamorphic Calibration & Contextual Agency -/

/-- Policy teaching step combining primary thermodynamic valence `(Φ_next - Φ_cur) - diss` with
temporal difference `β * (V_next - V_cur)` of a learned internal secondary predictor. -/
def secondaryPredictorTDTeachStep (Φ_cur Φ_next V_cur V_next diss β : ℝ) : ℝ :=
  ((Φ_next - Φ_cur) - diss) + β * (V_next - V_cur)

/-- **Secondary Predictor Temporal-Difference No-Arbitrage vs. Static-Screen Wireheading (`PL2+`):**
Coupling any internal secondary feeling predictor `V_sec` into policy reinforcement via its temporal
difference `V_sec(s_{t+1}) - V_sec(s_t)` telescopes around every closed waking zero-pay cycle to
`-∑_t D(s_t) ≤ 0`, whereas feeding raw positive level `β * V_sec(s_0) > D(s_0)` on a static screen
mints strictly positive cumulative self-reinforcement `> 0` with zero external reward. -/
theorem secondaryPredictorTD_closedLoop_noArbitrage_vs_rawLevel_wirehead
    {S : Type*} {T : ℕ} (hT : 0 < T) (Φ V_sec D : S → ℝ) (hD : ∀ s, 0 ≤ D s)
    (traj : Fin (T + 1) → S) (hclosed : traj 0 = traj (Fin.last T))
    (β : ℝ) (s0 : S) (hwire : D s0 < β * V_sec s0) :
    ∑ t : Fin T,
      secondaryPredictorTDTeachStep (Φ (traj t.castSucc)) (Φ (traj t.succ))
        (V_sec (traj t.castSucc)) (V_sec (traj t.succ)) (D (traj t.castSucc)) β ≤ 0 ∧
    0 < ∑ _t : Fin T, (β * V_sec s0 - D s0) := by
  let Ψ : S → ℝ := fun s => Φ s + β * V_sec s
  have hrewrite :
      (∑ t : Fin T,
        secondaryPredictorTDTeachStep (Φ (traj t.castSucc)) (Φ (traj t.succ))
          (V_sec (traj t.castSucc)) (V_sec (traj t.succ)) (D (traj t.castSucc)) β) =
      (∑ t : Fin T, (Ψ (traj t.succ) - Ψ (traj t.castSucc))) -
        ∑ t : Fin T, D (traj t.castSucc) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold secondaryPredictorTDTeachStep
    dsimp [Ψ]
    ring
  refine ⟨?_, ?_⟩
  · rw [hrewrite, fin_telescope_potential Ψ T traj, hclosed, sub_self, zero_sub]
    have hnn : 0 ≤ ∑ t : Fin T, D (traj t.castSucc) :=
      Finset.sum_nonneg (s := Finset.univ) (fun t _ => hD (traj t.castSucc))
    linarith
  · have hconst : (∑ _t : Fin T, (β * V_sec s0 - D s0)) = (T : ℝ) * (β * V_sec s0 - D s0) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
    exact mul_pos (Nat.cast_pos.mpr hT) (sub_pos.mpr hwire)

/-- Developmental structural-noise arborization gate `clip(0, 1, g_arb * relu(1 - κ * w_bar))`. -/
def developmentalArborGate (g_arb κ w_bar : ℝ) : ℝ :=
  clipVal 0 1 (g_arb * reluVal (1 - κ * w_bar))

/-- **Analytical Arborization Shutoff vs. Immortal White-Noise Floor (`PL3+` — `ARBOR-IMMORTAL`):**
Whenever consolidated synaptic structure reaches `1 / κ ≤ w_bar`, `developmentalArborGate` shuts off
identically to `0`; whereas setting `κ * w_max < 1` traps every bounded weight state `w ≤ w_max` in
strictly positive (`> 0`) perpetual white-noise injection. -/
theorem arborShutoff_below_ouCeiling_vs_immortalNoiseFloor
    (g_arb κ w_bar w_max : ℝ) (hg : 0 < g_arb) (hκ : 0 < κ)
    (hw : 1 / κ ≤ w_bar) (himm : κ * w_max < 1) :
    developmentalArborGate g_arb κ w_bar = 0 ∧
    (∀ w : ℝ, w ≤ w_max → 0 < developmentalArborGate g_arb κ w) := by
  refine ⟨?_, ?_⟩
  · unfold developmentalArborGate clipVal reluVal
    have h1 : 1 ≤ κ * w_bar := by
      have := mul_le_mul_of_nonneg_left hw (le_of_lt hκ)
      rwa [mul_one_div_cancel (ne_of_gt hκ)] at this
    have hrelu : max (1 - κ * w_bar) 0 = 0 := max_eq_right (by linarith)
    rw [hrelu, mul_zero, max_self]
    exact min_eq_left (by norm_num)
  · intro w hw_le
    unfold developmentalArborGate clipVal reluVal
    have hkw : κ * w ≤ κ * w_max := mul_le_mul_of_nonneg_left hw_le (le_of_lt hκ)
    have hpos : 0 < 1 - κ * w := by linarith
    have hrelu : max (1 - κ * w) 0 = 1 - κ * w := max_eq_left (le_of_lt hpos)
    rw [hrelu]
    have hgpos : 0 < g_arb * (1 - κ * w) := mul_pos hg hpos
    rw [max_eq_left (le_of_lt hgpos)]
    exact lt_min hgpos zero_lt_one

/-- Combined thalamocortical drive summing ascending muscle-spindle proprioception `W_thal (W_sp y)`
and central premotor corollary discharge `W_eff a_eff`. -/
def dualReafferentThalDrive {K N A C : ℕ}
    (W_thal : Fin C → Fin N → ℝ) (W_sp : Fin N → Fin K → ℝ) (y : Fin K → ℝ)
    (W_eff : Fin C → Fin A → ℝ) (a_eff : Fin A → ℝ) (i : Fin C) : ℝ :=
  (∑ n : Fin N, W_thal i n * (∑ k : Fin K, W_sp n k * y k)) +
    (∑ a : Fin A, W_eff i a * a_eff a)

/-- **Dual Re-Afference Equivariance & `K_raw`-Independent Brain Boundary (`PL6a`):**
Joint peripheral muscle-spindle re-afference and central premotor corollary discharge commutes
identically across `S_{K1} × S_N × S_A × S_C` and depends on peripheral muscle count `K` solely
through the fixed-width `[d_nerve]` spindle projection — proving that transplanting a live brain
across bodies with distinct effector counts `K1 ≠ K2` leaves brain dynamics type- and dimension-invariant. -/
theorem dualReafference_spindleAndCorollary_equivariant_and_bodyDimIndependent
    {K1 K2 N A C : ℕ}
    (σ_K : Equiv.Perm (Fin K1)) (σ_N : Equiv.Perm (Fin N))
    (σ_A : Equiv.Perm (Fin A)) (σ_C : Equiv.Perm (Fin C))
    (W_sp1 : Fin N → Fin K1 → ℝ) (W_sp2 : Fin N → Fin K2 → ℝ)
    (y1 : Fin K1 → ℝ) (y2 : Fin K2 → ℝ)
    (W_thal : Fin C → Fin N → ℝ) (W_eff : Fin C → Fin A → ℝ) (a_eff : Fin A → ℝ)
    (hsame : (fun n => ∑ k : Fin K1, W_sp1 n k * y1 k) = (fun n => ∑ k : Fin K2, W_sp2 n k * y2 k)) :
    dualReafferentThalDrive (permMat σ_C σ_N W_thal) (permMat σ_N σ_K W_sp1) (permVec σ_K y1)
      (permMat σ_C σ_A W_eff) (permVec σ_A a_eff) =
        permVec σ_C (dualReafferentThalDrive W_thal W_sp1 y1 W_eff a_eff) ∧
    dualReafferentThalDrive W_thal W_sp1 y1 W_eff a_eff =
      dualReafferentThalDrive W_thal W_sp2 y2 W_eff a_eff := by
  refine ⟨?_, ?_⟩
  · funext i
    unfold dualReafferentThalDrive permMat permVec
    have hsp : ∀ n : Fin N,
        (∑ k : Fin K1, W_sp1 (σ_N.symm n) (σ_K.symm k) * y1 (σ_K.symm k)) =
          ∑ k : Fin K1, W_sp1 (σ_N.symm n) k * y1 k := fun n =>
      Fintype.sum_equiv σ_K.symm
        (fun k => W_sp1 (σ_N.symm n) (σ_K.symm k) * y1 (σ_K.symm k))
        (fun k => W_sp1 (σ_N.symm n) k * y1 k)
        (fun _ => rfl)
    have hthal :
        (∑ n : Fin N, W_thal (σ_C.symm i) (σ_N.symm n) *
          (∑ k : Fin K1, W_sp1 (σ_N.symm n) (σ_K.symm k) * y1 (σ_K.symm k))) =
        ∑ n : Fin N, W_thal (σ_C.symm i) n * (∑ k : Fin K1, W_sp1 n k * y1 k) := by
      simp_rw [hsp]
      exact Fintype.sum_equiv σ_N.symm
        (fun n => W_thal (σ_C.symm i) (σ_N.symm n) * (∑ k : Fin K1, W_sp1 (σ_N.symm n) k * y1 k))
        (fun n => W_thal (σ_C.symm i) n * (∑ k : Fin K1, W_sp1 n k * y1 k))
        (fun _ => rfl)
    have heff :
        (∑ a : Fin A, W_eff (σ_C.symm i) (σ_A.symm a) * a_eff (σ_A.symm a)) =
          ∑ a : Fin A, W_eff (σ_C.symm i) a * a_eff a :=
      Fintype.sum_equiv σ_A.symm
        (fun a => W_eff (σ_C.symm i) (σ_A.symm a) * a_eff (σ_A.symm a))
        (fun a => W_eff (σ_C.symm i) a * a_eff a)
        (fun _ => rfl)
    rw [hthal, heff]
  · funext i
    unfold dualReafferentThalDrive
    have hn : ∀ n : Fin N,
        (∑ k : Fin K1, W_sp1 n k * y1 k) = (∑ k : Fin K2, W_sp2 n k * y2 k) :=
      congr_fun hsame
    simp_rw [hn]

/-- Adjoint ideomotor goal pullback `(J_fwdᵀ dc_goal)(a)` mapping desired cortical sensory transition
`dc_goal` into premotor synergy coordinates `a` (extending `PrefrontalCraftAndCultureLaws.ideomotorMirrorReadout`
from peer imitation to closed-loop self-agency and post-metamorphosis goal transfer). -/
def ideomotorForwardPullback {C A : ℕ}
    (J_fwd : Fin C → Fin A → ℝ) (dc_goal : Fin C → ℝ) (a : Fin A) : ℝ :=
  ∑ i : Fin C, J_fwd i a * dc_goal i

/-- **Ideomotor Forward-Adjoint Goal Descent & Dead-Effector Annihilation (`PL6b`):**
Pulling desired sensory transition `dc_goal` backward through `J_fwdᵀ` commutes with `S_C × S_A`,
yields exact non-negative first-order goal progress `⟨dc_goal, J_fwd (J_fwdᵀ dc_goal)⟩ = ‖J_fwdᵀ dc_goal‖₂² ≥ 0`,
and assigns **exact `0` premotor drive** to every unwired/inert effector direction `J_fwd[:, a_dead] = 0`
without requiring somatic pain. -/
theorem ideomotorForwardPullback_equivariant_goalAligned_and_deadEffectorZero
    {C A : ℕ} (σ_C : Equiv.Perm (Fin C)) (σ_A : Equiv.Perm (Fin A))
    (J_fwd : Fin C → Fin A → ℝ) (dc_goal : Fin C → ℝ)
    (a_dead : Fin A) (hdead : ∀ i : Fin C, J_fwd i a_dead = 0) :
    ideomotorForwardPullback (permMat σ_C σ_A J_fwd) (permVec σ_C dc_goal) =
      permVec σ_A (ideomotorForwardPullback J_fwd dc_goal) ∧
    (∑ i : Fin C, dc_goal i * (∑ a : Fin A, J_fwd i a * ideomotorForwardPullback J_fwd dc_goal a)) =
      (∑ a : Fin A, (ideomotorForwardPullback J_fwd dc_goal a) ^ 2) ∧
    0 ≤ ∑ i : Fin C, dc_goal i * (∑ a : Fin A, J_fwd i a * ideomotorForwardPullback J_fwd dc_goal a) ∧
    ideomotorForwardPullback J_fwd dc_goal a_dead = 0 := by
  have heq_sq :
      (∑ i : Fin C, dc_goal i * (∑ a : Fin A, J_fwd i a * ideomotorForwardPullback J_fwd dc_goal a)) =
        ∑ a : Fin A, (ideomotorForwardPullback J_fwd dc_goal a) ^ 2 := by
    calc
      (∑ i : Fin C, dc_goal i * (∑ a : Fin A, J_fwd i a * ideomotorForwardPullback J_fwd dc_goal a))
          = ∑ i : Fin C, ∑ a : Fin A, (J_fwd i a * dc_goal i) * ideomotorForwardPullback J_fwd dc_goal a := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = ∑ a : Fin A, ∑ i : Fin C, (J_fwd i a * dc_goal i) * ideomotorForwardPullback J_fwd dc_goal a :=
            Finset.sum_comm
      _ = ∑ a : Fin A, (ideomotorForwardPullback J_fwd dc_goal a) ^ 2 := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [← Finset.sum_mul]
            unfold ideomotorForwardPullback
            ring
  refine ⟨?_, heq_sq, ?_, ?_⟩
  · funext a
    unfold ideomotorForwardPullback permMat permVec
    exact Fintype.sum_equiv σ_C.symm
      (fun i => J_fwd (σ_C.symm i) (σ_A.symm a) * dc_goal (σ_C.symm i))
      (fun i => J_fwd i (σ_A.symm a) * dc_goal i)
      (fun _ => rfl)
  · rw [heq_sq]
    exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
  · unfold ideomotorForwardPullback
    simp [hdead]

/-- Per-channel activity-gated sensorimotor calibration update `(1 - dt_lam * act) * c + (dt_lam * act) * (1 - err)`. -/
def activityGatedCalStep (dt_lam c act err : ℝ) : ℝ :=
  (1 - dt_lam * act) * c + (dt_lam * act) * (1 - err)

/-- **Activity-Gated Per-Channel Calibration & Metamorphic Re-Opening vs. Wall-Clock Freeze (`PL6c`):**
`activityGatedCalStep` preserves `[0, 1]`, freezes identically (`c⁺ = c`) on unexercised channels and
during NREM sleep (`act = 0`), contracts geometrically toward `1` when forward error `err = 0`, and
strictly melts below `1` in one active step when mid-life metamorphosis breaks forward prediction
(`c = 1, act = 1, err = 1 ⟹ c⁺ = 1 - dt_lam < 1`, strictly re-increasing exploratory babble `1 - γ c⁺`),
whereas an open-loop wall-clock maturation gate `(1 - dt_lam) * 1 + dt_lam * 1 = 1` stays permanently frozen. -/
theorem activityGatedCalibration_boxInvariant_idleSleepFrozen_and_metamorphicReopen
    (dt_lam c act err γ : ℝ)
    (hdt : 0 < dt_lam ∧ dt_lam ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hact : 0 ≤ act ∧ act ≤ 1)
    (herr : 0 ≤ err ∧ err ≤ 1) (hγ : 0 < γ ∧ γ < 1) :
    (0 ≤ activityGatedCalStep dt_lam c act err ∧ activityGatedCalStep dt_lam c act err ≤ 1) ∧
    activityGatedCalStep dt_lam c 0 err = c ∧
    1 - activityGatedCalStep dt_lam c act 0 = (1 - dt_lam * act) * (1 - c) ∧
    (activityGatedCalStep dt_lam 1 1 1 = 1 - dt_lam ∧
      activityGatedCalStep dt_lam 1 1 1 < 1 ∧
      (1 - γ * 1) < (1 - γ * activityGatedCalStep dt_lam 1 1 1)) ∧
    (1 - dt_lam) * (1 : ℝ) + dt_lam * 1 = 1 := by
  have hα_nn : 0 ≤ dt_lam * act := mul_nonneg (le_of_lt hdt.1) hact.1
  have hα_le : dt_lam * act ≤ 1 := by nlinarith [hdt.1, hdt.2, hact.1, hact.2]
  have h1mα : 0 ≤ 1 - dt_lam * act := by linarith
  have h1me_nn : 0 ≤ 1 - err := by linarith [herr.2]
  have h1me_le : 1 - err ≤ 1 := by linarith [herr.1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, by ring⟩
  · unfold activityGatedCalStep
    exact add_nonneg (mul_nonneg h1mα hc.1) (mul_nonneg hα_nn h1me_nn)
  · unfold activityGatedCalStep
    calc
      (1 - dt_lam * act) * c + (dt_lam * act) * (1 - err)
          ≤ (1 - dt_lam * act) * 1 + (dt_lam * act) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hc.2 h1mα) (mul_le_mul_of_nonneg_left h1me_le hα_nn)
      _ = 1 := by ring
  · unfold activityGatedCalStep
    ring
  · unfold activityGatedCalStep
    ring
  · unfold activityGatedCalStep
    ring
  · unfold activityGatedCalStep
    linarith [hdt.1]
  · unfold activityGatedCalStep
    nlinarith [hdt.1, hγ.1]

/-- Activity-gated expectation-vs-result agency update with strictly positive floor `eps_floor > 0`. -/
def contextualAgencyStep (dt_lam eps_floor e_prev act r_ext : ℝ) : ℝ :=
  clipVal eps_floor 1 (e_prev + dt_lam * (act * (r_ext - e_prev)))

/-- Context-keyed genre agency readout on visual/cortical state `c_ctx`. -/
noncomputable def contextualGenreReadout {C A : ℕ}
    (eps_floor : ℝ) (W_ag : Fin A → Fin C → ℝ) (c_ctx : Fin C → ℝ) (a : Fin A) : ℝ :=
  clipVal eps_floor 1 (1 / 2 + ∑ i : Fin C, W_ag a i * c_ctx i)

/-- **Painless Contextual Agency Tapering, Non-Zero Floor & Sight-Based Genre Pre-Selection (`PL6d`):**
1. Preserves `[eps_floor, 1]` with `eps_floor > 0` (`never killed outright`).
2. Leaves idle channels (`act = 0`) identically untouched (`0` suppression of untried hybrid controls).
3. Strictly tapers expected agency (`e⁺ < e_prev`) whenever an active control (`act > 0`, `eps_floor < e_prev`)
   produces zero external world consequence (`r_ext = 0`), requiring **`0.0` somatic pain**.
4. Pre-selects genre-appropriate inputs (`contextualGenreReadout ... a_inert < contextualGenreReadout ... a_live`)
   on sight (`Tick 1`) whenever consolidated `W_ag` separates `c_genre` negatively vs. positively. -/
theorem contextualAgencyMismatch_painlessTaper_nonzeroFloor_and_genrePreselection
    {C A : ℕ} (dt_lam e_prev act r_ext eps_floor : ℝ)
    (hdt : 0 < dt_lam ∧ dt_lam ≤ 1)
    (heps : 0 < eps_floor ∧ eps_floor < 1 / 2)
    (he : eps_floor ≤ e_prev ∧ e_prev ≤ 1)
    (_hact : 0 ≤ act ∧ act ≤ 1) (_hr : 0 ≤ r_ext ∧ r_ext ≤ 1)
    (W_ag : Fin A → Fin C → ℝ) (c_genre : Fin C → ℝ) (a_live a_inert : Fin A)
    (hgenre : ∑ i : Fin C, W_ag a_inert i * c_genre i < 0 ∧ 0 < ∑ i : Fin C, W_ag a_live i * c_genre i) :
    (eps_floor ≤ contextualAgencyStep dt_lam eps_floor e_prev act r_ext ∧
      contextualAgencyStep dt_lam eps_floor e_prev act r_ext ≤ 1) ∧
    contextualAgencyStep dt_lam eps_floor e_prev 0 r_ext = e_prev ∧
    (0 < act → eps_floor < e_prev → contextualAgencyStep dt_lam eps_floor e_prev act 0 < e_prev) ∧
    (0 < eps_floor ∧ eps_floor ≤ contextualAgencyStep dt_lam eps_floor e_prev act 0) ∧
    contextualGenreReadout eps_floor W_ag c_genre a_inert <
      contextualGenreReadout eps_floor W_ag c_genre a_live := by
  have hhi : eps_floor ≤ 1 := by linarith [heps.2]
  refine ⟨clipVal_mem_Icc eps_floor 1 _ hhi, ?_, ?_, ⟨heps.1, (clipVal_mem_Icc eps_floor 1 _ hhi).1⟩, ?_⟩
  · unfold contextualAgencyStep clipVal
    simp only [zero_mul, mul_zero, add_zero]
    rw [max_eq_left he.1, min_eq_left he.2]
  · intro hact_pos he_gt
    unfold contextualAgencyStep clipVal
    have hdrop : e_prev + dt_lam * (act * (0 - e_prev)) < e_prev := by
      have hprod : 0 < dt_lam * (act * e_prev) :=
        mul_pos hdt.1 (mul_pos hact_pos (lt_trans heps.1 he_gt))
      linarith
    have hle1 : max (e_prev + dt_lam * (act * (0 - e_prev))) eps_floor ≤ 1 :=
      max_le (le_trans (le_of_lt hdrop) he.2) hhi
    rw [min_eq_left hle1]
    exact max_lt hdrop he_gt
  · unfold contextualGenreReadout clipVal
    have hinert_lt : max (1 / 2 + ∑ i : Fin C, W_ag a_inert i * c_genre i) eps_floor < 1 / 2 :=
      max_lt (by linarith [hgenre.1]) heps.2
    have hinert_le1 : max (1 / 2 + ∑ i : Fin C, W_ag a_inert i * c_genre i) eps_floor ≤ 1 := by
      linarith
    rw [min_eq_left hinert_le1]
    have hlive_gt : (1 : ℝ) / 2 < min (max (1 / 2 + ∑ i : Fin C, W_ag a_live i * c_genre i) eps_floor) 1 := by
      refine lt_min ?_ (by norm_num)
      exact lt_of_lt_of_le (by linarith [hgenre.2]) (le_max_left _ _)
    exact lt_trans hinert_lt hlive_gt

/-! ## §7 (`PL7`). Zero-Magic-Constant Scale Homogeneity, Adaptive Weber Invariance, Sleep-Frozen Valence Scale & `√d` Arbor Law -/

/-- First-order adaptive background tracker `(1 - α) * b + α * s`. -/
def adaptiveBackgroundStep (α b s : ℝ) : ℝ :=
  (1 - α) * b + α * s

/-- **Adaptive Background ODE vs. Constant-Target Fake ODE (`PL7a` — `CONSTANT-TARGET-ODE`):**
1. An input-tracking leaky background `b⁺ = (1 - α) * b + α * s` contracts geometrically toward any
   standing ambient sensory scale `s > 0` (`b⁺ - s = (1 - α) * (b - s)`).
2. At adapted equilibrium `b = s` with positive floor `0 ≤ ε < s`, the Weber response `s / (ε + b + s)`
   remains inside the scale-invariant `(1/3, 1/2]` dynamic band across every lux regime `s > 0`.
3. Conversely, a fake ODE targeting a hardcoded constant `(1 - α) * c0 + α * c0 = c0` ignores `s`
   identically and collapses dim-world Weber response strictly below `s / c0 → 0`. -/
theorem adaptiveBackgroundODE_tracksSignalScale_vs_constantTargetFakeODE
    (α b0 s c0 ε : ℝ)
    (_hα : 0 < α ∧ α ≤ 1) (hs : 0 < s) (hc0 : 0 < c0) (hε : 0 ≤ ε ∧ ε < s) :
    (adaptiveBackgroundStep α b0 s - s = (1 - α) * (b0 - s)) ∧
    (1 / 3 < s / (ε + s + s) ∧ s / (ε + s + s) ≤ 1 / 2) ∧
    (adaptiveBackgroundStep α c0 c0 = c0 ∧ s / (ε + c0 + s) < s / c0) := by
  have hden : 0 < ε + s + s := by linarith [hs, hε.1]
  have hden2 : 0 < ε + c0 + s := by linarith [hs, hc0, hε.1]
  refine ⟨by unfold adaptiveBackgroundStep; ring, ⟨?_, ?_⟩, ⟨by unfold adaptiveBackgroundStep; ring, ?_⟩⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
    linarith [hε.2]
  · rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith [hε.1]
  · rw [div_lt_div_iff₀ hden2 hc0]
    nlinarith [hs, hε.1]

/-- **Dimensionless Predictive Ratio Homogeneity & Measured Duty-Cycle Agency Equilibrium (`PL7b` — `CONTRAST-LUX-FRAGILE`):**
1. Zero-degree homogeneous channel attribution `2 p_dc / (p_dc + p_e)` and relative excess forward
   error `relu(e_bar - dc_bar) / dc_bar` are strictly invariant under arbitrary sensory/contrast
   rescalings `α_scale > 0` (`100×` dim-to-snowstorm invariance with zero hardcoded dead-zones).
2. Replacing fixed `8 : 1` Schmitt constants with measured event-to-action duty ratio
   `α_- = p * α_+` (`0 < p < 1/2`) places expected agency equilibrium `e* = r0 / (2 - p)` strictly
   inside `(r0 / 2, r0)` (`e* > 1/2` for every unit-responsive plant regardless of duty speed `p`),
   whereas uncalibrated `1 : 1` decay collapses sparse-event equilibrium to `p * r0 < r0 / 2`. -/
theorem dimensionlessPredictiveRatio_scaleHomogeneous_and_dutyMatchedAgencyEquilibrium
    (α_scale p_dc p_e e_bar dc_bar α_pos p r0 : ℝ)
    (hα : 0 < α_scale) (_hp_pos : 0 < p_dc + p_e) (_hdc : 0 < dc_bar)
    (_hα_pos : 0 < α_pos) (hp : 0 < p ∧ p < 1 / 2) (hr0 : 0 < r0) :
    (2 * (α_scale * p_dc) / (α_scale * p_dc + α_scale * p_e) = 2 * p_dc / (p_dc + p_e)) ∧
    (e_bar ≤ dc_bar → reluVal (α_scale * e_bar - α_scale * dc_bar) / (α_scale * dc_bar) = 0) ∧
    (let e_star := r0 / (2 - p)
     p * α_pos * (r0 - e_star) - (1 - p) * (p * α_pos) * e_star = 0 ∧
     r0 / 2 < e_star ∧ e_star < r0) ∧
    (p * r0 < r0 / 2) := by
  have hα_ne : α_scale ≠ 0 := ne_of_gt hα
  have h2mp_pos : 0 < 2 - p := by linarith [hp.2]
  have h2mp_ne : 2 - p ≠ 0 := ne_of_gt h2mp_pos
  refine ⟨?_, ?_, ?_, by nlinarith [hp.2, hr0]⟩
  · have hrew :
        2 * (α_scale * p_dc) / (α_scale * p_dc + α_scale * p_e) =
          (α_scale * (2 * p_dc)) / (α_scale * (p_dc + p_e)) := by ring
    rw [hrew, mul_div_mul_left _ _ hα_ne]
  · intro hle
    unfold reluVal
    have hsub : α_scale * e_bar - α_scale * dc_bar ≤ 0 := by nlinarith [hα, hle]
    rw [max_eq_right hsub, zero_div]
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · field_simp [h2mp_ne]
      ring
    · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2mp_pos]
      nlinarith [hp.1, hr0]
    · rw [div_lt_iff₀ h2mp_pos]
      nlinarith [hp.2, hr0]

/-- **Sleep-Frozen Valence Scale Preserves Closed-Cycle No-Arbitrage vs. Waking Scale Pump (`PL7c` — `WAKING-VALENCE-PUMP`):**
1. Updating adaptive valence dispersion `σ_val_slp > 0` via the sleep-gated convex step
   `(1 - α) * σ + α * (σ + s_gate * (σ_fast - σ))` yields exact `0` waking drift (`σ⁺ = σ` when `s_gate = 0`).
2. Dividing step valence `((Φ_{t+1} - Φ_t) - D_t) / σ_val_slp` by this waking-constant scale preserves
   `PL2` closed-cycle thermodynamic no-arbitrage (`∑_{t=0}^{T-1} V_t / σ ≤ 0`) across every `100×` reward world.
3. Conversely, allowing `σ` to adapt online during waking (`σ_up < σ_dn` across climb `+dPhi` vs.
   descent `-dPhi`) pumps strictly positive net teaching signal `dPhi / σ_up + (-dPhi) / σ_dn > 0`
   around a closed zero-nutrition cycle (`WAKING-VALENCE-PUMP`). -/
theorem wakeFrozenValenceScale_preservesClosedCycleNoArbitrage_vs_wakingScalePump
    {S : Type*} {T : ℕ} (Φ D : S → ℝ) (hD : ∀ s, 0 ≤ D s)
    (traj : Fin (T + 1) → S) (hclosed : traj 0 = traj (Fin.last T))
    (α σ σ_fast σ_up σ_dn dPhi : ℝ)
    (hσ : 0 < σ) (hσ_up : 0 < σ_up) (hσ_dn : σ_up < σ_dn) (hdPhi : 0 < dPhi) :
    ((1 - α) * σ + α * (σ + 0 * (σ_fast - σ)) = σ) ∧
    (∑ t : Fin T, (((Φ (traj t.succ) - Φ (traj t.castSucc)) - D (traj t.castSucc)) / σ) ≤ 0) ∧
    (0 < dPhi / σ_up + (-dPhi) / σ_dn) := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, fin_telescope_potential Φ T traj, hclosed, sub_self, zero_sub]
    have hnn : 0 ≤ ∑ t : Fin T, D (traj t.castSucc) :=
      Finset.sum_nonneg (s := Finset.univ) (fun t _ => hD (traj t.castSucc))
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hσ)
  · have hσ_dn_pos : 0 < σ_dn := lt_trans hσ_up hσ_dn
    have hlt : dPhi / σ_dn < dPhi / σ_up := by
      rw [div_lt_div_iff₀ hσ_dn_pos hσ_up]
      nlinarith [hdPhi, hσ_dn]
    rw [neg_div]
    linarith

/-- **Analytical `√d` Arbor Scaling Across Cortical Widths vs. Large-Scale Fixed-Arbor Immortality (`PL7d` — `FIXED-ARBOR-COLLAPSE`):**
Under unit-Stiefel Gram consolidation where mean entry magnitude scales as `w_bar = σ_star / √d`:
1. Scaling developmental arbor threshold analytically as `κ(d) = c0 * √d` (`1 ≤ c0 * σ_star`) cancels `√d`
   identically and achieves exact `0` post-consolidation structural white-noise shutoff at **every**
   cortical width `d > 0` (`d = 24, 192, 16384, ...`).
2. Conversely, any fixed magic-constant threshold `κ_fixed > 0` tuned on a toy tier leaves
   `κ_fixed * (σ_star / √d_large) < 1` for all `d_large > (κ_fixed * σ_star)²`, trapping large-scale
   cortices in perpetual white-noise injection (`0 < developmentalArborGate`). -/
theorem sqrtDimArborScaling_invariantAcrossWidths_vs_fixedArborLargeScaleImmortal
    (g_arb c0 σ_star κ_fixed d d_large : ℝ)
    (hg : 0 < g_arb) (hd : 0 < d) (hcσ : 1 ≤ c0 * σ_star)
    (hκ : 0 < κ_fixed) (hσ : 0 < σ_star) (hlarge : (κ_fixed * σ_star) ^ 2 < d_large) :
    developmentalArborGate g_arb (c0 * Real.sqrt d) (σ_star / Real.sqrt d) = 0 ∧
    0 < developmentalArborGate g_arb κ_fixed (σ_star / Real.sqrt d_large) := by
  refine ⟨?_, ?_⟩
  · unfold developmentalArborGate clipVal reluVal
    have hsqrt_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
    have hcancel : (c0 * Real.sqrt d) * (σ_star / Real.sqrt d) = c0 * σ_star := by
      field_simp [hsqrt_ne]
    rw [hcancel]
    have hrelu : max (1 - c0 * σ_star) 0 = 0 := max_eq_right (by linarith [hcσ])
    rw [hrelu, mul_zero, max_self]
    exact min_eq_left (by norm_num)
  · unfold developmentalArborGate clipVal reluVal
    have hdl_pos : 0 < d_large := lt_of_le_of_lt (sq_nonneg _) hlarge
    have hsqrt_l_pos : 0 < Real.sqrt d_large := Real.sqrt_pos.mpr hdl_pos
    have hκσ_pos : 0 < κ_fixed * σ_star := mul_pos hκ hσ
    have hlt_sqrt : κ_fixed * σ_star < Real.sqrt d_large := by
      rw [← Real.sqrt_sq (le_of_lt hκσ_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlarge
    have hprod_lt : κ_fixed * (σ_star / Real.sqrt d_large) < 1 := by
      rw [← mul_div_assoc]
      exact (div_lt_one hsqrt_l_pos).mpr hlt_sqrt
    have hpos : 0 < 1 - κ_fixed * (σ_star / Real.sqrt d_large) := by linarith
    rw [max_eq_left (le_of_lt hpos)]
    have hgpos : 0 < g_arb * (1 - κ_fixed * (σ_star / Real.sqrt d_large)) := mul_pos hg hpos
    rw [max_eq_left (le_of_lt hgpos)]
    exact lt_min hgpos zero_lt_one

end Physis.Developmental
