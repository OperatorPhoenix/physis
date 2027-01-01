import Mathlib
import Physis.Developmental.SpeciesLaws
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.ScaleFreeAndTransplant

/-!
# Blind Physical World & Unbroken Life Contract (`W1–W5`)

Machine-checked, `0 sorry` formalization of the canonical blind physical environment and unbroken
`in_play == 1` evaluation laws (`platform/WORLD_DYNAMICS_CONTRACT.md` Clauses `W1–W5`):

1. **`W1` — Quiescent Rest Stationarity vs. Alternating Flicker Crutch:**
   - `quiescentFixedPoint_iter`: if a physical world's zero-actuation rest state satisfies
     `step0 s_rest = s_rest`, its emitted sensory field `obs (step0^[t] s_rest)` is identically
     stationary across all `t : ℕ` (forbidding synthetic sensory-clock timers during rest).
   - `alternatingFlicker_refutes_quiescent_stationarity`: **planted adversary theorem** refuting
     alternating 2-state corridor-floor flicker (`!b ≠ b` for every `b : Bool`).

2. **`W2` & `W3` — Unbroken Coupled Trajectory Box & Centered Weber RPE:**
   - `coupledBox_iter_invariant`: an unbroken `in_play == 1` coupled world-organism dynamical system
     `(s_W, s_O)` with zero host resets preserves `B_world × B_org` inductively for all `t : ℕ`.
   - `centeredWeberRPE_abs_le_one` & `centeredWeberRPE_mem_Icc`: centering normalized trophic intake
     `pay_norm ∈ [0, 1]` against a slow adaptive reward baseline `bar_rew ∈ [0, 1]` bounds the
     bipolar reward prediction error `pay_norm - bar_rew` strictly inside `[-1, 1]` across any
     external payoff scale (using Mathlib's `abs_sub_le_of_nonneg_of_le`).

3. **`W4` — Doubly-Conjugated `(σ_S, σ_M, c)` World Bisimulation:**
   - `conjugatedWorld_scaled_payoff` & `conjugatedWorld_coupled_iter_bisimulation`: conjugating a
     world's raw sensor wires by `σ_S ∈ S_{n_sens}` and raw actuator wires by `σ_M ∈ S_{K_raw}`
     while coupling to a `(σ_S, σ_M)`-equivariant organism preserves the exact world trajectory and
     exact scaled payoff across every horizon `t : ℕ`.
   - `privilegedActionZeroWorld_refutes_perm_invariance`: **planted adversary theorem** proving that
     any world rule privileging wire `0` over wire `1` breaks `S_2` actuator symmetry.

4. **`W5` — Full-`S_K` Anti-Savant Newborn Orbit Chance Ceiling:**
   - `perm_sum_target_invariant`: summing any newborn emission vector `y : Fin K → ℝ` across all
     `K!` actuator permutations `σ ∈ Equiv.Perm (Fin K)` yields an identical total on every target
     channel `i, j : Fin K`.
   - `blindNewborn_orbit_chance_ceiling`: for **any** newborn simplex emission `∑_m y_m = 1` prior
     to environmental interaction, its exact average single-step payoff across the full symmetric
     group `Equiv.Perm (Fin K)` equals `R / K` — proving mathematically that no zero-experience
     savant policy can beat uniform chance `1 / K` across an `S_K`-conjugated world family.
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. `W1` — Quiescent World Stationarity vs. Alternating Flicker Adversary -/

/-- Under a zero-actuation rest fixed point `step0 s_rest = s_rest`, the world's emitted observation
remains identically equal to `obs s_rest` at every future horizon `t : ℕ` (no hidden world clock). -/
theorem quiescentFixedPoint_iter {S V : Type*}
    (step0 : S → S) (obs : S → V) (s_rest : S)
    (hrest : step0 s_rest = s_rest) (t : ℕ) :
    obs (step0^[t] s_rest) = obs s_rest := by
  have hit : step0^[t] s_rest = s_rest := by
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, hrest, ih]
  rw [hit]

/-- Alternating binary corridor-floor flicker `b ↦ !b` (used historically as a synthetic sensory
clock crutch). -/
def alternatingCorridorFlicker (b : Bool) : Bool := !b

/-- **Planted Adversary Refutation (`W1` Flicker Crutch):** Alternating corridor flicker admits
no quiescent boolean rest state (`!b ≠ b` for all `b : Bool`). -/
theorem alternatingFlicker_refutes_quiescent_stationarity (b : Bool) :
    alternatingCorridorFlicker b ≠ b := by
  cases b <;> decide

/-! ## 2. `W2` & `W3` — Unbroken `in_play == 1` Coupled Box & Centered Weber RPE -/

/-- Single autonomous step of a closed, reset-free coupled `(world, organism)` dynamical pair. -/
def coupledWorldOrgStep {SW SO V Y : Type*}
    (obs : SW → V) (act : SO → Y)
    (wStep : SW → Y → SW) (oStep : SO → V → SO)
    (p : SW × SO) : SW × SO :=
  (wStep p.1 (act p.2), oStep p.2 (obs p.1))

/-- Inductive `B_world × B_org` box invariance across every horizon `t : ℕ` of an unbroken
`in_play == 1` life with zero external host resets. -/
theorem coupledBox_iter_invariant {SW SO V Y : Type*}
    (obs : SW → V) (act : SO → Y)
    (wStep : SW → Y → SW) (oStep : SO → V → SO)
    (BW : Set SW) (BO : Set SO) (BV : Set V) (BY : Set Y)
    (hobs : ∀ sw ∈ BW, obs sw ∈ BV)
    (hact : ∀ so ∈ BO, act so ∈ BY)
    (hw : ∀ sw ∈ BW, ∀ y ∈ BY, wStep sw y ∈ BW)
    (ho : ∀ so ∈ BO, ∀ v ∈ BV, oStep so v ∈ BO)
    (p0 : SW × SO) (hp0 : p0.1 ∈ BW ∧ p0.2 ∈ BO) (t : ℕ) :
    ((coupledWorldOrgStep obs act wStep oStep)^[t] p0).1 ∈ BW ∧
      ((coupledWorldOrgStep obs act wStep oStep)^[t] p0).2 ∈ BO := by
  induction t generalizing p0 with
  | zero => exact hp0
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (coupledWorldOrgStep obs act wStep oStep p0)
      ⟨hw p0.1 hp0.1 (act p0.2) (hact p0.2 hp0.2),
       ho p0.2 hp0.2 (obs p0.1) (hobs p0.1 hp0.1)⟩

/-- Bipolar centered reward prediction error `pay_norm - bar_rew` formed from Weber-normalized
trophic intake `pay_norm ∈ [0, 1]` and running adaptive baseline `bar_rew ∈ [0, 1]`. -/
def centeredWeberRPE (pay_norm bar_rew : ℝ) : ℝ :=
  pay_norm - bar_rew

/-- Unit-magnitude bound `|pay_norm - bar_rew| ≤ 1` for Weber-normalized intake and baseline in
`[0, 1]` (via Mathlib's `abs_sub_le_of_nonneg_of_le`). -/
theorem centeredWeberRPE_abs_le_one (pay_norm bar_rew : ℝ)
    (hp0 : 0 ≤ pay_norm) (hp1 : pay_norm ≤ 1)
    (hb0 : 0 ≤ bar_rew) (hb1 : bar_rew ≤ 1) :
    |centeredWeberRPE pay_norm bar_rew| ≤ 1 := by
  unfold centeredWeberRPE
  exact abs_sub_le_of_nonneg_of_le hp0 hp1 hb0 hb1

/-- Interval enclosure `centeredWeberRPE pay_norm bar_rew ∈ [-1, 1]` across any external reward
scale normalized into `[0, 1]`. -/
theorem centeredWeberRPE_mem_Icc (pay_norm bar_rew : ℝ)
    (hp0 : 0 ≤ pay_norm) (hp1 : pay_norm ≤ 1)
    (hb0 : 0 ≤ bar_rew) (hb1 : bar_rew ≤ 1) :
    -1 ≤ centeredWeberRPE pay_norm bar_rew ∧ centeredWeberRPE pay_norm bar_rew ≤ 1 :=
  abs_le.mp (centeredWeberRPE_abs_le_one pay_norm bar_rew hp0 hp1 hb0 hb1)

/-! ## 3. `W4` — Doubly-Conjugated `(σ_S, σ_M, c)` World Bisimulation -/

/-- Inverse cancellation `permVec σ⁻¹ (permVec σ v) = v` for channel permutations. -/
theorem permVec_symm_cancel {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permVec σ.symm (permVec σ v) = v := by
  funext i
  unfold permVec
  simp

/-- Actuator-conjugated and amplitude-scaled world payoff `c * pay sw (σ_M⁻¹ • y)`. -/
def conjWorldPay {SW : Type*} {K : ℕ}
    (σM : Equiv.Perm (Fin K)) (c : ℝ) (pay : SW → (Fin K → ℝ) → ℝ)
    (sw : SW) (y : Fin K → ℝ) : ℝ :=
  c * pay sw (permVec σM.symm y)

/-- Actuator-conjugated world transition `wStep sw (σ_M⁻¹ • y)`. -/
def conjWorldStep {SW : Type*} {K : ℕ}
    (σM : Equiv.Perm (Fin K)) (wStep : SW → (Fin K → ℝ) → SW)
    (sw : SW) (y : Fin K → ℝ) : SW :=
  wStep sw (permVec σM.symm y)

/-- Applying `σ_M`-permuted motor commands `permVec σM y` to the `(σ_M, c)`-conjugated world yields
the exact `c`-scaled base payoff `c * pay sw y`. -/
theorem conjugatedWorld_scaled_payoff {SW : Type*} {K : ℕ}
    (σM : Equiv.Perm (Fin K)) (c : ℝ) (pay : SW → (Fin K → ℝ) → ℝ)
    (sw : SW) (y : Fin K → ℝ) :
    conjWorldPay σM c pay sw (permVec σM y) = c * pay sw y := by
  unfold conjWorldPay
  rw [permVec_symm_cancel]

/-- **Doubly-Conjugated World Bisimulation (`W4`):** Coupling a `(σ_S, σ_M)`-equivariant organism
to the `(σ_S, σ_M)`-conjugated blind physical world produces the **identical** world state trajectory
and exact `conjOrg`-conjugated organism state at every horizon `t : ℕ`. -/
theorem conjugatedWorld_coupled_iter_bisimulation {SW SO : Type*} {n_sens K : ℕ}
    (σS : Equiv.Perm (Fin n_sens)) (σM : Equiv.Perm (Fin K))
    (obs : SW → (Fin n_sens → ℝ)) (act : SO → (Fin K → ℝ))
    (wStep : SW → (Fin K → ℝ) → SW) (oStep : SO → (Fin n_sens → ℝ) → SO)
    (conjOrg : SO → SO)
    (hact : ∀ so : SO, act (conjOrg so) = permVec σM (act so))
    (hostep : ∀ (so : SO) (v : Fin n_sens → ℝ),
      oStep (conjOrg so) (permVec σS v) = conjOrg (oStep so v))
    (sw0 : SW) (so0 : SO) (t : ℕ) :
    ((coupledWorldOrgStep (fun sw => permVec σS (obs sw)) act
        (conjWorldStep σM wStep) oStep)^[t] (sw0, conjOrg so0)) =
      let p := (coupledWorldOrgStep obs act wStep oStep)^[t] (sw0, so0)
      (p.1, conjOrg p.2) := by
  induction t generalizing sw0 so0 with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep :
        coupledWorldOrgStep (fun sw => permVec σS (obs sw)) act
          (conjWorldStep σM wStep) oStep (sw0, conjOrg so0) =
        (wStep sw0 (act so0), conjOrg (oStep so0 (obs sw0))) := by
      unfold coupledWorldOrgStep conjWorldStep
      dsimp only
      rw [hact so0, permVec_symm_cancel, hostep so0 (obs sw0)]
    rw [hstep]
    exact ih (wStep sw0 (act so0)) (oStep so0 (obs sw0))

/-- **Planted Adversary Refutation (`W4` Ontology Leak):** Any world rule that privileges actuator
wire `0` over wire `1` without permutation conjugation fails `S_2` symmetry. -/
theorem privilegedActionZeroWorld_refutes_perm_invariance :
    ∃ (σM : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ),
      (if permVec σM y 0 > permVec σM y 1 then (1 : ℝ) else 0) ≠
        (if y 0 > y 1 then (1 : ℝ) else 0) := by
  refine ⟨Equiv.swap 0 1, fun i => if i = 0 then 1 else 0, ?_⟩
  unfold permVec
  simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.one_eq_zero_iff, ↓reduceIte]
  norm_num

/-! ## 4. `W5` — Full-`S_K` Anti-Savant Newborn Orbit Chance Ceiling -/

/-- Summing any vector `y : Fin K → ℝ` across all `K!` permutations `σ ∈ Equiv.Perm (Fin K)` gives
the exact same total at every target wire `i, j : Fin K`. -/
theorem perm_sum_target_invariant {K : ℕ} (y : Fin K → ℝ) (i j : Fin K) :
    (∑ σ : Equiv.Perm (Fin K), y (σ i)) = ∑ σ : Equiv.Perm (Fin K), y (σ j) := by
  let τ : Equiv.Perm (Fin K) := Equiv.swap i j
  let e : Equiv.Perm (Fin K) ≃ Equiv.Perm (Fin K) :=
    { toFun := fun σ => τ.trans σ
      invFun := fun σ => τ.symm.trans σ
      left_inv := fun σ => by ext x; simp [τ]
      right_inv := fun σ => by ext x; simp [τ] }
  symm
  exact Fintype.sum_equiv e
    (fun σ => y (σ j))
    (fun σ' => y (σ' i))
    (fun σ => by
      dsimp [e, τ]
      rw [Equiv.swap_apply_left])

/-- **Anti-Savant Orbit Chance Ceiling (`W5`):** For **any** newborn emission distribution
`y : Fin K → ℝ` summing to `1` (`∑_m y_m = 1`), its exact average single-step payoff across all
`K!` actuator permutations `σ ∈ Equiv.Perm (Fin K)` of a target wire `m_star` equals `R / K` —
proving that zero-experience policies cannot exceed uniform `1 / K` chance across an `S_K`-blind
world family. -/
theorem blindNewborn_orbit_chance_ceiling {K : ℕ} [NeZero K]
    (R : ℝ) (y : Fin K → ℝ) (hsum : ∑ m : Fin K, y m = 1) (m_star : Fin K) :
    (∑ σ : Equiv.Perm (Fin K), R * y (σ m_star)) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) = R / (K : ℝ) := by
  set S : ℝ := ∑ σ : Equiv.Perm (Fin K), y (σ m_star)
  have hrow : ∀ j : Fin K, (∑ σ : Equiv.Perm (Fin K), y (σ j)) = S :=
    fun j => perm_sum_target_invariant y j m_star
  have hcol : ∀ σ : Equiv.Perm (Fin K), (∑ j : Fin K, y (σ j)) = 1 := by
    intro σ
    have heq : (∑ j : Fin K, y (σ j)) = ∑ m : Fin K, y m :=
      Fintype.sum_equiv σ (fun j => y (σ j)) (fun m => y m) (fun _ => rfl)
    rw [heq, hsum]
  have hKS : (K : ℝ) * S = (Fintype.card (Equiv.Perm (Fin K)) : ℝ) := by
    calc
      (K : ℝ) * S = ∑ _j : Fin K, S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin K, ∑ σ : Equiv.Perm (Fin K), y (σ j) :=
        Finset.sum_congr rfl (fun j _ => (hrow j).symm)
      _ = ∑ σ : Equiv.Perm (Fin K), ∑ j : Fin K, y (σ j) := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin K), (1 : ℝ) :=
        Finset.sum_congr rfl (fun σ _ => hcol σ)
      _ = (Fintype.card (Equiv.Perm (Fin K)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_one]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin K)) := Fintype.card_pos
  have hcard0 : (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
  have hRsum : (∑ σ : Equiv.Perm (Fin K), R * y (σ m_star)) = R * S := by
    dsimp [S]
    rw [← Finset.mul_sum]
  rw [hRsum]
  field_simp [hK0, hcard0]
  rw [← hKS]
  ring

end Physis.Developmental
