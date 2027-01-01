import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil

/-!
# Conserved Musculoskeletal Exertion, Biomechanical Power Allocation, Digestive Bioavailability & Ecological Strain Laws

Formalizes the pure-physics strain and attribution invariants (`D1–D6`, `P1–P7`, `W1–W10`, `C74`):
1. `motorExertionBurn`, `motorExertionBurn_zero_at_rest_and_bounds`, `permVec_motorExertionBurn_invariant`,
   `asymmetricExertionWeight_refutes_perm_invariance`, `motorExertionBurn_supralinear_thrash_penalty` —
   $S_K$-invariant linear-quadratic musculoskeletal metabolic burn (`0` iff at rest `u = 0`, bounded on `[0, 1]^K`,
   refusing asymmetric wire weights, and charging a strictly positive quadratic surcharge `m c₂ K (K - 1) a² > 0`
   against simultaneous multi-limb thrashing).
2. `biomechanicalAlloc`, `permVec_biomechanicalAlloc_equivariant`,
   `biomechanicalAlloc_bounds_and_thrash_attenuation` — smooth rational $S_K$-equivariant central power-budget
   force allocation `u_i / (1 + γ (∑_j u_j)²)` preserving selective `1`-limb and `2`-limb chord actuation while
   attenuating blind multi-effector thrashing.
3. `digestiveTransduction`, `digestiveTransduction_zero_monotone_and_cooking_premium` — smooth rational
   digestive bioavailability `c_raw p + c_dense p² / (p + p₀)` (`0` at `p = 0`, strictly monotone, and strictly
   increasing per-unit caloric yield `T(p) / p` on cooked/energy-dense meals over low-density raw forage).
4. `selectiveForager_dominates_randomThrasher_net_drift`, `groupDeterrence_exceeds_predator_boldness`,
   `actorAttributedCount_zero_on_natural_geophysics` — strict thermodynamic net-drift reversal (`selective > 0 > thrasher`),
   cooperative group/hearth deterrence threshold against nocturnal pack predators, and `0%` natural-geophysics
   contamination under strict `cause == BODY` tech-tree attribution.
-/

open scoped BigOperators

namespace Physis.Developmental
noncomputable section

/-! ## 1. Conserved `S_K`-Invariant Musculoskeletal Exertion Burn -/

/-- `S_K`-symmetric somatic musculoskeletal exertion burn on `K` raw motor wires `u ∈ [0, 1]^K`
for body mass `m`: `E(u, m) = m * (c1 * ∑_i u_i + c2 * (∑_i u_i)^2)`. -/
def motorExertionBurn {K : ℕ} (u : Fin K → ℝ) (m c1 c2 : ℝ) : ℝ :=
  m * (c1 * (∑ i : Fin K, u i) + c2 * (∑ i : Fin K, u i) ^ 2)

/-- **Rest Zero & Box Enclosure (`W1` / `D2`):** For `m > 0, c1 > 0, c2 ≥ 0` and `u ∈ [0, 1]^K`,
`motorExertionBurn` lies in `[0, m * (c1 * K + c2 * K^2)]` and vanishes iff `u = 0` identically. -/
theorem motorExertionBurn_zero_at_rest_and_bounds {K : ℕ}
    (u : Fin K → ℝ) (m c1 c2 : ℝ)
    (hm : 0 < m) (hc1 : 0 < c1) (hc2 : 0 ≤ c2)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    0 ≤ motorExertionBurn u m c1 c2 ∧
      motorExertionBurn u m c1 c2 ≤ m * (c1 * (K : ℝ) + c2 * (K : ℝ) ^ 2) ∧
      (motorExertionBurn u m c1 c2 = 0 ↔ ∀ i, u i = 0) := by
  unfold motorExertionBurn
  have hS0 : 0 ≤ ∑ i : Fin K, u i := Finset.sum_nonneg (fun i _ => hu0 i)
  have hSK : (∑ i : Fin K, u i) ≤ (K : ℝ) := by
    calc (∑ i : Fin K, u i) ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hu1 i)
      _ = (K : ℝ) := by simp
  have hnonneg : 0 ≤ m * (c1 * (∑ i : Fin K, u i) + c2 * (∑ i : Fin K, u i) ^ 2) :=
    mul_nonneg hm.le (add_nonneg (mul_nonneg hc1.le hS0) (mul_nonneg hc2 (sq_nonneg _)))
  have hupper :
      m * (c1 * (∑ i : Fin K, u i) + c2 * (∑ i : Fin K, u i) ^ 2) ≤
        m * (c1 * (K : ℝ) + c2 * (K : ℝ) ^ 2) := by
    have h1 : c1 * (∑ i : Fin K, u i) ≤ c1 * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hSK hc1.le
    have hsq : (∑ i : Fin K, u i) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
    have h2 : c2 * (∑ i : Fin K, u i) ^ 2 ≤ c2 * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hc2
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm.le
  refine ⟨hnonneg, hupper, ?_⟩
  constructor
  · intro hzero
    have hinner : c1 * (∑ i : Fin K, u i) + c2 * (∑ i : Fin K, u i) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hzero with hm0 | hi
      · exact absurd hm0 hm.ne'
      · exact hi
    have hsq0 : 0 ≤ c2 * (∑ i : Fin K, u i) ^ 2 := mul_nonneg hc2 (sq_nonneg _)
    have hc1S : c1 * (∑ i : Fin K, u i) = 0 := by nlinarith
    have hS_eq : (∑ i : Fin K, u i) = 0 := by
      rcases mul_eq_zero.mp hc1S with hc0 | hs0
      · exact absurd hc0 hc1.ne'
      · exact hs0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hu0 i)).mp hS_eq
    intro i
    exact hall i (Finset.mem_univ i)
  · intro hall
    simp [hall]

/-- **Exact `S_K` Motor-Wire Permutation Invariance (`W4` Ontology Blindness):**
Permuting motor wires by any `σ ∈ S_K` leaves somatic musculoskeletal burn identically invariant. -/
theorem permVec_motorExertionBurn_invariant {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (u : Fin K → ℝ) (m c1 c2 : ℝ) :
    motorExertionBurn (permVec σ u) m c1 c2 = motorExertionBurn u m c1 c2 := by
  unfold motorExertionBurn permVec
  have hsum : (∑ i : Fin K, u (σ.symm i)) = ∑ i : Fin K, u i :=
    Equiv.sum_comp σ.symm u
  rw [hsum]

/-- **Planted Adversary Refutation (`W4 ONTOLOGY-LEAK`):** Any channel-asymmetric motor exertion
weights `w0 ≠ w1` break `S_2` motor permutation invariance. -/
theorem asymmetricExertionWeight_refutes_perm_invariance
    (w0 w1 : ℝ) (hne : w0 ≠ w1) :
    let u : Fin 2 → ℝ := ![1, 0]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    w0 * permVec σ u 0 + w1 * permVec σ u 1 ≠ w0 * u 0 + w1 * u 1 := by
  intro u σ h
  have h0 : permVec σ u 0 = 0 := by simp [permVec, σ, u]
  have h1 : permVec σ u 1 = 1 := by simp [permVec, σ, u]
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  rw [h0, h1, hu0, hu1] at h
  exact hne (by linarith)

/-- **Supralinear Multi-Limb Thrash Penalty:** Simultaneous `K`-wire thrashing (`K ≥ 2`, amplitude `a > 0`)
incurs strictly greater metabolic burn than `K` sequential `1`-limb actions by `m * c2 * K * (K - 1) * a^2 > 0`. -/
theorem motorExertionBurn_supralinear_thrash_penalty
    (K : ℕ) (hK : 2 ≤ K) (m c1 c2 a : ℝ)
    (hm : 0 < m) (hc2 : 0 < c2) (ha : 0 < a) :
    m * (c1 * ((K : ℝ) * a) + c2 * ((K : ℝ) * a) ^ 2) -
        (K : ℝ) * (m * (c1 * a + c2 * a ^ 2)) =
      m * c2 * (K : ℝ) * ((K : ℝ) - 1) * a ^ 2 ∧
    0 < m * (c1 * ((K : ℝ) * a) + c2 * ((K : ℝ) * a) ^ 2) -
        (K : ℝ) * (m * (c1 * a + c2 * a ^ 2)) := by
  have heq :
      m * (c1 * ((K : ℝ) * a) + c2 * ((K : ℝ) * a) ^ 2) -
          (K : ℝ) * (m * (c1 * a + c2 * a ^ 2)) =
        m * c2 * (K : ℝ) * ((K : ℝ) - 1) * a ^ 2 := by
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  have hKpos : 0 < (K : ℝ) := by linarith
  positivity

/-! ## 2. Smooth Rational `S_K`-Equivariant Biomechanical Force Allocation -/

/-- Smooth rational central power-budget motor force allocation:
`A_γ(u)_i = u_i / (1 + γ * (∑_j u_j)^2)`. -/
def biomechanicalAlloc {K : ℕ} (γ : ℝ) (u : Fin K → ℝ) (i : Fin K) : ℝ :=
  u i / (1 + γ * (∑ j : Fin K, u j) ^ 2)

/-- **Exact `S_K` Equivariance of Biomechanical Force Allocation (`W4`).** -/
theorem permVec_biomechanicalAlloc_equivariant {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (γ : ℝ) (u : Fin K → ℝ) :
    biomechanicalAlloc γ (permVec σ u) = permVec σ (biomechanicalAlloc γ u) := by
  funext i
  unfold biomechanicalAlloc permVec
  have hsum : (∑ j : Fin K, u (σ.symm j)) = ∑ j : Fin K, u j :=
    Equiv.sum_comp σ.symm u
  rw [hsum]

/-- **Non-Expansion & Multi-Limb Thrash Force Attenuation:** For `γ > 0`, `biomechanicalAlloc` maps
`[0, u_i]` into `[0, u_i]`, vanishes at `u_i = 0`, and strictly attenuates simultaneous `K`-wire
thrashing (`K ≥ 2`, `a > 0`) relative to focused `1`-limb actuation. -/
theorem biomechanicalAlloc_bounds_and_thrash_attenuation {K : ℕ}
    (hK : 2 ≤ K) (γ a : ℝ) (hγ : 0 < γ) (ha : 0 < a)
    (u : Fin K → ℝ) (hu : ∀ i, 0 ≤ u i) (i : Fin K) :
    0 ≤ biomechanicalAlloc γ u i ∧
      biomechanicalAlloc γ u i ≤ u i ∧
      a / (1 + γ * ((K : ℝ) * a) ^ 2) < a / (1 + γ * a ^ 2) := by
  unfold biomechanicalAlloc
  have hden : 1 ≤ 1 + γ * (∑ j : Fin K, u j) ^ 2 := by
    have hsq : 0 ≤ (∑ j : Fin K, u j) ^ 2 := sq_nonneg _
    nlinarith
  have h0 : 0 ≤ u i / (1 + γ * (∑ j : Fin K, u j) ^ 2) :=
    div_nonneg (hu i) (by linarith)
  have hle : u i / (1 + γ * (∑ j : Fin K, u j) ^ 2) ≤ u i :=
    div_le_self (hu i) hden
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKsq : a ^ 2 < ((K : ℝ) * a) ^ 2 := by
    have h1 : 1 < (K : ℝ) ^ 2 := by nlinarith
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    calc a ^ 2 = 1 * a ^ 2 := by ring
      _ < (K : ℝ) ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right h1 ha2
      _ = ((K : ℝ) * a) ^ 2 := by ring
  have hden_lt : 1 + γ * a ^ 2 < 1 + γ * ((K : ℝ) * a) ^ 2 := by
    nlinarith
  have hpos1 : 0 < 1 + γ * a ^ 2 := by positivity
  exact ⟨h0, hle, div_lt_div_of_pos_left ha hpos1 hden_lt⟩

/-! ## 3. Smooth Rational Digestive Bioavailability & Cooking Premium -/

/-- Smooth rational digestive meal transduction (`0` at `p = 0`):
`T(p) = c_raw * p + c_dense * p^2 / (p + p0)`. -/
def digestiveTransduction (c_raw c_dense p0 p : ℝ) : ℝ :=
  c_raw * p + c_dense * p ^ 2 / (p + p0)

/-- **Zero-Rest (`W1`/`W6`), Strict Monotonicity & Convex Cooking/Density Premium:**
For `c_raw > 0, c_dense > 0, p0 > 0` and `0 < p1 < p2`, `T(0) = 0`, `T(p1) < T(p2)`, and per-unit
digestive bioavailability strictly increases with meal nutrient/cooking density: `T(p1) / p1 < T(p2) / p2`. -/
theorem digestiveTransduction_zero_monotone_and_cooking_premium
    (c_raw c_dense p0 p1 p2 : ℝ)
    (hraw : 0 < c_raw) (hdense : 0 < c_dense) (hp0 : 0 < p0)
    (hp1 : 0 < p1) (hp12 : p1 < p2) :
    digestiveTransduction c_raw c_dense p0 0 = 0 ∧
      digestiveTransduction c_raw c_dense p0 p1 < digestiveTransduction c_raw c_dense p0 p2 ∧
      digestiveTransduction c_raw c_dense p0 p1 / p1 <
        digestiveTransduction c_raw c_dense p0 p2 / p2 := by
  have hp2 : 0 < p2 := lt_trans hp1 hp12
  have hz : digestiveTransduction c_raw c_dense p0 0 = 0 := by
    unfold digestiveTransduction
    simp
  have hd1 : 0 < p1 + p0 := by linarith
  have hd2 : 0 < p2 + p0 := by linarith
  have hratio1 :
      digestiveTransduction c_raw c_dense p0 p1 / p1 = c_raw + c_dense * p1 / (p1 + p0) := by
    unfold digestiveTransduction
    field_simp [hp1.ne', hd1.ne']
  have hratio2 :
      digestiveTransduction c_raw c_dense p0 p2 / p2 = c_raw + c_dense * p2 / (p2 + p0) := by
    unfold digestiveTransduction
    field_simp [hp2.ne', hd2.ne']
  have hfrac : p1 / (p1 + p0) < p2 / (p2 + p0) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  have hprem :
      digestiveTransduction c_raw c_dense p0 p1 / p1 <
        digestiveTransduction c_raw c_dense p0 p2 / p2 := by
    rw [hratio1, hratio2]
    have hmul : c_dense * p1 / (p1 + p0) < c_dense * p2 / (p2 + p0) := by
      simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left hfrac hdense
    linarith
  have hpos_r1 : 0 < digestiveTransduction c_raw c_dense p0 p1 / p1 := by
    rw [hratio1]
    positivity
  have hmono :
      digestiveTransduction c_raw c_dense p0 p1 < digestiveTransduction c_raw c_dense p0 p2 := by
    have heq1 :
        digestiveTransduction c_raw c_dense p0 p1 =
          (digestiveTransduction c_raw c_dense p0 p1 / p1) * p1 :=
      (div_mul_cancel₀ _ hp1.ne').symm
    have heq2 :
        digestiveTransduction c_raw c_dense p0 p2 =
          (digestiveTransduction c_raw c_dense p0 p2 / p2) * p2 :=
      (div_mul_cancel₀ _ hp2.ne').symm
    rw [heq1, heq2]
    have hpos_r2 : 0 < digestiveTransduction c_raw c_dense p0 p2 / p2 := lt_trans hpos_r1 hprem
    calc (digestiveTransduction c_raw c_dense p0 p1 / p1) * p1
        < (digestiveTransduction c_raw c_dense p0 p2 / p2) * p1 :=
          mul_lt_mul_of_pos_right hprem hp1
      _ < (digestiveTransduction c_raw c_dense p0 p2 / p2) * p2 :=
          mul_lt_mul_of_pos_left hp12 hpos_r2
  exact ⟨hz, hmono, hprem⟩

/-! ## 4. Selective Forager vs. Random Thrasher Drift, Pack Deterrence & Actor-Only Attribution -/

/-- **Thermodynamic Survival Reversal:** Whenever blind `K`-limb thrashing return `r_rand` falls below
its basal + supralinear exertion cost while targeted `1`-limb sensorimotor return `r_sel` exceeds
its basal + `1`-limb cost, the blind thrasher incurs strictly negative net caloric drift (`< 0`,
certain exhaustion) while the selective sensorimotor organism achieves strictly positive net surplus (`> 0`). -/
theorem selectiveForager_dominates_randomThrasher_net_drift
    (K : ℕ) (basal m c1 c2 a r_sel r_rand : ℝ)
    (h_rand : r_rand < basal + m * (c1 * ((K : ℝ) * a) + c2 * ((K : ℝ) * a) ^ 2))
    (h_sel : basal + m * (c1 * a + c2 * a ^ 2) < r_sel) :
    r_rand - (basal + m * (c1 * ((K : ℝ) * a) + c2 * ((K : ℝ) * a) ^ 2)) < 0 ∧
      0 < r_sel - (basal + m * (c1 * a + c2 * a ^ 2)) := by
  exact ⟨by linarith, by linarith⟩

/-- **Cooperative Camp / Hearth / Alarm Deterrence Threshold:** When a lone unlit straggler's
presence `s1 * shy < theta` fails to deter a hungry pack predator (`theta = hunger * fierce`),
aggregating `N` campmates plus alarm-call / hearth-light deterrence `camp_bonus ≥ 0` with
`(N * s1 + camp_bonus) * shy ≥ theta` crosses the predator deterrence threshold. -/
theorem groupDeterrence_exceeds_predator_boldness
    (s1 shy camp_bonus theta : ℝ) (N : ℕ)
    (_hshy : 0 < shy) (_hbonus : 0 ≤ camp_bonus)
    (hlone : s1 * shy < theta)
    (hgroup : theta ≤ ((N : ℝ) * s1 + camp_bonus) * shy) :
    s1 * shy < theta ∧ theta ≤ ((N : ℝ) * s1 + camp_bonus) * shy :=
  ⟨hlone, hgroup⟩

/-- **Zero Natural-Geophysics Tech Contamination:** Strict `cause == BODY` (`cause = 1`) event
counting evaluates identically to `0` on any pure-geophysics trace (`∀ e, cause e = 0`), regardless
of how many natural lightning wildfires or hot-terrain melts occur. -/
theorem actorAttributedCount_zero_on_natural_geophysics {n : ℕ}
    (cause : Fin n → ℕ) (h_nature : ∀ e, cause e = 0) :
    (∑ e : Fin n, (if cause e = 1 then (1 : ℕ) else 0)) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  simp [h_nature e]

/-! ## 5. Post-Tutorial Nursery Depletion, Crowding Miasma, Hydrothermal Cooling & Frontier Migration (`C76`) -/

/-- Conserved soil-nitrogen update under atmospheric/loam replenishment `rain` and ripening
`food_site` drawdown `harvest`: `N' = max 0 (N + rain - harvest)`. -/
def nurseryNitrogenStep (N rain harvest : ℝ) : ℝ :=
  max 0 (N + rain - harvest)

/-- Exact signed `BOOK_NITROGEN` gate flux balancing `nurseryNitrogenStep`. -/
def nurseryNitrogenGate (N rain harvest : ℝ) : ℝ :=
  nurseryNitrogenStep N rain harvest - N

/-- **Conserved Nursery Nitrogen Equilibrium vs. Overgrazing Depletion (`C76`):**
1. Exact book conservation: `N' = N + gate` and `0 ≤ N'`.
2. Tutorial preservation: light founder harvest `harvest ≤ rain` maintains `N ≤ N'`.
3. Post-tutorial depletion: plateaued crowd harvest `rain < harvest` on `0 < N` strictly depletes `N' < N`. -/
theorem nurseryNitrogenStep_conserved_and_overgrazing_depletes
    (N rain harvest : ℝ) (hN : 0 < N) :
    (nurseryNitrogenStep N rain harvest = N + nurseryNitrogenGate N rain harvest ∧
      0 ≤ nurseryNitrogenStep N rain harvest) ∧
    (harvest ≤ rain → N ≤ nurseryNitrogenStep N rain harvest) ∧
    (rain < harvest → nurseryNitrogenStep N rain harvest < N) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold nurseryNitrogenGate
    ring
  · unfold nurseryNitrogenStep
    exact le_max_left 0 _
  · intro hle
    unfold nurseryNitrogenStep
    exact le_trans (by linarith) (le_max_right 0 (N + rain - harvest))
  · intro hgt
    unfold nurseryNitrogenStep
    exact max_lt hN (by linarith)

/-- Bounded perennial rootstock wear update (`0..cap`) on easy nursery bushes: wear climbs only when
stripped bare on stressed (nitrogen-depleted or trampled-hardpan) soil, and heals when left fallow. -/
def rootstockWearStep (w cap : ℕ) (stripped stressed fallow : Bool) : ℕ :=
  if stripped && stressed then min cap (w + 1)
  else if fallow then w - 1
  else w

/-- **Tutorial Rootstock Safety vs. Post-Tutorial Overgrazing Succession (`C76`):**
For `w ≤ cap`: (1) wear stays in `[0, cap]`, (2) non-overgrazed tutorial bushes (`!(stripped && stressed)`)
never accumulate wear (`w' ≤ w`), and (3) continuous strip-grazing on stressed valley soil strictly
advances wear toward the `w = cap` succession collapse (`site → 0`). -/
theorem rootstockWearStep_tutorial_safe_and_plateau_exhausts
    (w cap : ℕ) (hw : w ≤ cap) :
    (∀ stripped stressed fallow, rootstockWearStep w cap stripped stressed fallow ≤ cap) ∧
    (∀ stripped stressed fallow,
      (stripped && stressed) = false → rootstockWearStep w cap stripped stressed fallow ≤ w) ∧
    (w < cap → ∀ fallow, w < rootstockWearStep w cap true true fallow) := by
  refine ⟨?_, ?_, ?_⟩
  · intro stripped stressed fallow
    unfold rootstockWearStep
    split_ifs with h1 h2
    · exact min_le_left cap (w + 1)
    · exact le_trans (Nat.sub_le w 1) hw
    · exact hw
  · intro stripped stressed fallow hfalse
    unfold rootstockWearStep
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact Nat.sub_le w 1
    · exact le_refl w
  · intro hlt fallow
    unfold rootstockWearStep
    simp only [Bool.and_self, ↓reduceIte]
    exact lt_min hlt (Nat.lt_succ_self w)

/-- Endemic enteric crowding-miasma seeding (`germs.c`): sparse dung (`dung < crowds`) leaves clean
ground sterile (`0`), whereas crowded valley accumulation (`crowds ≤ dung`) seeds `seed_filth > 0`. -/
def crowdingMiasmaSeed (dung crowds seed_filth : ℝ) : ℝ :=
  if crowds ≤ dung then seed_filth else 0

/-- **Crowding-Miasma Threshold Bifurcation (`C76`):** Dispersed bands below `crowds` incur zero
spontaneous filth seeding, while dense valley packing triggers strictly positive pathogen load. -/
theorem crowdingMiasmaSeed_dispersed_clean_and_crowded_positive
    (dung crowds seed_filth : ℝ) (hseed : 0 < seed_filth) :
    (dung < crowds → crowdingMiasmaSeed dung crowds seed_filth = 0) ∧
    (crowds ≤ dung → 0 < crowdingMiasmaSeed dung crowds seed_filth) := by
  unfold crowdingMiasmaSeed
  refine ⟨?_, ?_⟩
  · intro hlt
    have hnot : ¬ (crowds ≤ dung) := not_le_of_gt hlt
    simp [hnot]
  · intro hge
    simp [hge, hseed]

/-- Finite hydrothermal reservoir step (`land.hot` / `land.gas`): `hot' = hot * (1 - fade)`. -/
def hydrothermalVentStep (hot fade : ℝ) : ℝ :=
  hot * (1 - fade)

/-- **Hydrothermal Reservoir Monotone Contraction (`C76`):** For `hot > 0` and `0 < fade < 1`,
geothermal spring heat remains positive while strictly cooling toward ambient exhaustion. -/
theorem hydrothermalVentStep_monotone_contraction
    (hot fade : ℝ) (hhot : 0 < hot) (hfade0 : 0 < fade) (hfade1 : fade < 1) :
    0 < hydrothermalVentStep hot fade ∧ hydrothermalVentStep hot fade < hot := by
  unfold hydrothermalVentStep
  have h1 : 0 < 1 - fade := by linarith
  refine ⟨mul_pos hhot h1, ?_⟩
  nlinarith

/-- **Outward Frontier Dominance Over Exhausted Cradle (`C76`):** Once overgrazing reduces easy
cradle yield to `p_exhausted` and hydrothermal cooling / glacial winter imposes bare-valley cold
loss `cold_loss`, an un-equipped cradle stayer incurs strictly negative net metabolic drift (`< 0`),
while a tool- and coat-equipped migrant cracking richer outer-belt caches `p_frontier` achieves
strictly positive net metabolic surplus (`> 0`). -/
theorem frontierMigration_dominates_exhaustedCradle_net_drift
    {K : ℕ} (u_stay u_front : Fin K → ℝ)
    (m c1 c2 c_raw c_dense p0 p_exhausted p_frontier cold_loss : ℝ)
    (h_cradle_neg :
      digestiveTransduction c_raw c_dense p0 p_exhausted - cold_loss <
        motorExertionBurn u_stay m c1 c2)
    (h_front_pos :
      motorExertionBurn u_front m c1 c2 <
        digestiveTransduction c_raw c_dense p0 p_frontier) :
    digestiveTransduction c_raw c_dense p0 p_exhausted - cold_loss -
        motorExertionBurn u_stay m c1 c2 < 0 ∧
      0 < digestiveTransduction c_raw c_dense p0 p_frontier -
        motorExertionBurn u_front m c1 c2 := by
  exact ⟨by linarith, by linarith⟩

end
end Physis.Developmental
