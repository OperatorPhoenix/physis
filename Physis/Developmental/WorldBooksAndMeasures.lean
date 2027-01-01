import Mathlib
import Physis.Developmental.SymmetryAndStencil
import Physis.Developmental.BlindWorldContract

/-!
# World Books, Fair Shares, Blindness, Rest & Noise-Proof Measures

Laws of the whole-number world kernel (clauses `W1`-`W10`): the quarter rule conserves, never goes
negative and comes to rest; chance gated by activity keeps rest still; deposits are refused, never
clipped; shares are body-blind; reactions are checked once, as a matrix; nourishment cannot be minted;
tested generators certify the whole symmetry group; matter is name-blind; laws have a light cone; and
five facts that make the measures safe from noise.
-/

open scoped BigOperators

namespace Physis.Developmental

/-! ## 1. The quarter rule -/

/-- Flow across one edge: rate `k / q` times the drop `d`, rounded toward zero. -/
def truncFlux (k q d : ℤ) : ℤ := (k * d).tdiv q

theorem truncFlux_antisymm (k q d : ℤ) : truncFlux k q (-d) = -truncFlux k q d := by
  unfold truncFlux
  rw [mul_neg, Int.neg_tdiv]

theorem truncFlux_between {k q d : ℤ} (hk : 0 ≤ k) (hq : 0 < q) :
    (0 ≤ d → 0 ≤ truncFlux k q d ∧ q * truncFlux k q d ≤ k * d) ∧
      (d ≤ 0 → truncFlux k q d ≤ 0 ∧ k * d ≤ q * truncFlux k q d) := by
  have pos : ∀ e : ℤ, 0 ≤ e → 0 ≤ truncFlux k q e ∧ q * truncFlux k q e ≤ k * e := fun e he =>
    ⟨Int.tdiv_nonneg (mul_nonneg hk he) hq.le, Int.mul_tdiv_self_le (mul_nonneg hk he)⟩
  refine ⟨pos d, fun hd => ?_⟩
  have h := pos (-d) (by linarith)
  rw [truncFlux_antisymm] at h
  constructor <;> linarith [h.1, h.2]

/-- **Planted Adversary (shift-right rounding):** rounding down destroys one unit on a single edge. -/
theorem floorFlux_leaks_one_unit : (64 * (1 : ℤ)) / 1024 + (64 * (-1 : ℤ)) / 1024 = -1 := by
  norm_num

/-- The engine's `k_flow`: out of a place holding `a` into one holding `b`, never more than a quarter of
what the giver holds. -/
def quarterFlow (k drop a b : ℤ) : ℤ := max (min (truncFlux k 1024 drop) (a / 4)) (-(b / 4))

/-- Both ends of an edge compute the same number. -/
theorem quarterFlow_antisymm {k drop a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    quarterFlow k (-drop) b a = -quarterFlow k drop a b := by
  unfold quarterFlow
  rw [truncFlux_antisymm]
  omega

/-- The quarter rule's two ceilings: a quarter of the giver, and strictly less than a quarter of the drop,
downhill. -/
theorem quarterFlow_bounds {k drop a b : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ 255) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * quarterFlow k drop a b ≤ a ∧
      4 * quarterFlow k drop a b ^ 2 + |quarterFlow k drop a b| ≤ drop * quarterFlow k drop a b := by
  have hb' := truncFlux_between (k := k) (q := 1024) (d := drop) hk0 (by norm_num)
  set t := truncFlux k 1024 drop with ht
  have hq : quarterFlow k drop a b = max (min t (a / 4)) (-(b / 4)) := rfl
  set f := quarterFlow k drop a b with hf
  refine ⟨by rw [hq]; omega, ?_⟩
  rcases le_total 0 drop with h | h
  · obtain ⟨h1, h2⟩ := hb'.1 h
    have hf0 : 0 ≤ f := by rw [hq]; omega
    have hft : f ≤ t := by rw [hq]; omega
    have h3 : 4 * t + 1 ≤ drop ∨ t = 0 := by
      by_cases h0 : t = 0
      · exact Or.inr h0
      · have h5 : 1024 * t ≤ 255 * drop := h2.trans (mul_le_mul_of_nonneg_right hk h)
        left; omega
    rw [abs_of_nonneg hf0]
    rcases h3 with h3 | h3
    · nlinarith
    · have : f = 0 := by omega
      rw [this]; norm_num
  · obtain ⟨h1, h2⟩ := hb'.2 h
    have hf0 : f ≤ 0 := by rw [hq]; omega
    have hft : t ≤ f := by rw [hq]; omega
    have h3 : drop ≤ 4 * t - 1 ∨ t = 0 := by
      by_cases h0 : t = 0
      · exact Or.inr h0
      · have h5 : 255 * drop ≤ 1024 * t := (mul_le_mul_of_nonpos_right hk h).trans h2
        left; omega
    rw [abs_of_nonpos hf0]
    rcases h3 with h3 | h3
    · nlinarith
    · have : f = 0 := by omega
      rw [this]; norm_num

/-- Four-neighbour land: `step d i` is the neighbour of `i` in direction `d`, `opp` the way back. -/
structure FourWay (V : Type*) where
  step : Fin 4 → V → V
  opp : Fin 4 → Fin 4
  back : ∀ d i, step (opp d) (step d i) = i
  opp_opp : ∀ d, opp (opp d) = d

/-- One simultaneous tick of stuff `x` running downhill over fixed ground `g` with edge rates `k`. -/
def quarterStep {V : Type*} (L : FourWay V) (k : Fin 4 → V → ℤ) (g x : V → ℤ) (i : V) : ℤ :=
  x i - ∑ d, quarterFlow (k d i) (x i + g i - (x (L.step d i) + g (L.step d i))) (x i) (x (L.step d i))

variable {V : Type*} [Fintype V] (L : FourWay V) (k : Fin 4 → V → ℤ) (g : V → ℤ)

/-- Summing an edge quantity from both ends. -/
theorem fourWay_sum_swap (F : V → Fin 4 → ℤ) :
    ∑ i, ∑ d, F i d = ∑ i, ∑ d, F (L.step d i) (L.opp d) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : V × Fin 4 → V × Fin 4 := fun p => (L.step p.2 p.1, L.opp p.2)
  have he : Function.Involutive e := fun p => by simp [e, L.back, L.opp_opp]
  exact (Equiv.sum_comp he.toPerm fun p : V × Fin 4 => F p.1 p.2).symm

/-- **Quarter Rule, Books:** the total is conserved to the last unit. -/
theorem quarterStep_total_conserved (hk : ∀ d i, k (L.opp d) (L.step d i) = k d i) (x : V → ℤ)
    (hx : ∀ i, 0 ≤ x i) : ∑ i, quarterStep L k g x i = ∑ i, x i := by
  have h := fourWay_sum_swap L fun i d =>
    quarterFlow (k d i) (x i + g i - (x (L.step d i) + g (L.step d i))) (x i) (x (L.step d i))
  have h' : ∑ i, ∑ d, quarterFlow (k (L.opp d) (L.step d i))
      (x (L.step d i) + g (L.step d i) - (x (L.step (L.opp d) (L.step d i)) +
        g (L.step (L.opp d) (L.step d i)))) (x (L.step d i)) (x (L.step (L.opp d) (L.step d i))) =
      -∑ i, ∑ d, quarterFlow (k d i) (x i + g i - (x (L.step d i) + g (L.step d i))) (x i)
        (x (L.step d i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [L.back, hk, ← quarterFlow_antisymm (hx _) (hx _), neg_sub]
  unfold quarterStep
  rw [Finset.sum_sub_distrib]
  linarith

omit [Fintype V] in
/-- **Quarter Rule, Floor:** nothing goes below zero, so nothing is ever clipped. -/
theorem quarterStep_nonneg (hk0 : ∀ d i, 0 ≤ k d i) (hk1 : ∀ d i, k d i ≤ 255) (x : V → ℤ)
    (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ quarterStep L k g x i := by
  unfold quarterStep
  have h := fun d => (quarterFlow_bounds (drop := x i + g i - (x (L.step d i) + g (L.step d i)))
    (hk0 d i) (hk1 d i) (hx i) (hx (L.step d i))).1
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

/-- The height-weighted sum of squares that the quarter rule can only lower. -/
def settleEnergy (g x : V → ℤ) : ℤ := ∑ i, (x i ^ 2 + 2 * g i * x i)

/-- **Quarter Rule, Settling:** a tick that moves anything lowers `settleEnergy`. -/
theorem quarterStep_energy_drop (hk : ∀ d i, k (L.opp d) (L.step d i) = k d i)
    (hk0 : ∀ d i, 0 ≤ k d i) (hk1 : ∀ d i, k d i ≤ 255) (x : V → ℤ) (hx : ∀ i, 0 ≤ x i)
    (hmove : quarterStep L k g x ≠ x) : settleEnergy g (quarterStep L k g x) < settleEnergy g x := by
  set f : V → Fin 4 → ℤ := fun i d =>
    quarterFlow (k d i) (x i + g i - (x (L.step d i) + g (L.step d i))) (x i) (x (L.step d i)) with hf
  have hstep : ∀ i, quarterStep L k g x i = x i - ∑ d, f i d := fun i => rfl
  have hanti : ∀ i d, f (L.step d i) (L.opp d) = -f i d := by
    intro i d
    simp only [hf]
    rw [L.back, hk, ← quarterFlow_antisymm (hx _) (hx _), neg_sub]
  have hb : ∀ i d, 4 * f i d ^ 2 + |f i d| ≤ (x i + g i - (x (L.step d i) + g (L.step d i))) * f i d :=
    fun i d => (quarterFlow_bounds (hk0 d i) (hk1 d i) (hx i) (hx _)).2
  have hcross : 2 * ∑ i, ∑ d, (x i + g i) * f i d =
      ∑ i, ∑ d, (x i + g i - (x (L.step d i) + g (L.step d i))) * f i d := by
    have h := fourWay_sum_swap L fun i d => (x i + g i) * f i d
    simp only [hanti] at h
    have h2 : ∑ i, ∑ d, (x i + g i - (x (L.step d i) + g (L.step d i))) * f i d =
        ∑ i, ∑ d, (x i + g i) * f i d + ∑ i, ∑ d, (x (L.step d i) + g (L.step d i)) * -f i d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hsq : ∀ i, (∑ d, f i d) ^ 2 ≤ ∑ d, 4 * f i d ^ 2 := by
    intro i
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    nlinarith [sq_nonneg (f i 0 - f i 1), sq_nonneg (f i 0 - f i 2), sq_nonneg (f i 0 - f i 3),
      sq_nonneg (f i 1 - f i 2), sq_nonneg (f i 1 - f i 3), sq_nonneg (f i 2 - f i 3)]
  have hexp : settleEnergy g (quarterStep L k g x) =
      settleEnergy g x - 2 * ∑ i, ∑ d, (x i + g i) * f i d + ∑ i, (∑ d, f i d) ^ 2 := by
    unfold settleEnergy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hstep]
    ring
  have hsum : ∑ i, (∑ d, f i d) ^ 2 + ∑ i, ∑ d, |f i d| ≤
      ∑ i, ∑ d, (x i + g i - (x (L.step d i) + g (L.step d i))) * f i d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hb i d
    rw [Finset.sum_add_distrib] at h
    linarith [hsq i]
  have hpos : 0 < ∑ i, ∑ d, |f i d| := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun d _ => abs_nonneg _) ?_
    intro h0
    apply hmove
    funext i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) => abs_nonneg (f i d)).1 h0.symm i (Finset.mem_univ i)
    have h2 := fun d => abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
      abs_nonneg (f i d)).1 h1 d (Finset.mem_univ d))
    rw [hstep, Finset.sum_eq_zero fun d _ => h2 d, sub_zero]
  rw [hexp, hcross]
  linarith

/-- **The Still World Is Reached (`W1`):** whatever the ground, loose stuff comes to rest in finitely many
ticks and then never moves again. -/
theorem quarterStep_reaches_rest (hk : ∀ d i, k (L.opp d) (L.step d i) = k d i)
    (hk0 : ∀ d i, 0 ≤ k d i) (hk1 : ∀ d i, k d i ≤ 255) (hg : ∀ i, 0 ≤ g i) (x : V → ℤ)
    (hx : ∀ i, 0 ≤ x i) :
    ∃ T : ℕ, quarterStep L k g ((quarterStep L k g)^[T] x) = (quarterStep L k g)^[T] x := by
  induction' hn : (settleEnergy g x).toNat using Nat.strong_induction_on with n ih generalizing x
  by_cases h : quarterStep L k g x = x
  · exact ⟨0, h⟩
  · have hlt := quarterStep_energy_drop L k g hk hk0 hk1 x hx h
    have hx' := quarterStep_nonneg L k g hk0 hk1 x hx
    have h0 : 0 ≤ settleEnergy g (quarterStep L k g x) := Finset.sum_nonneg fun i _ =>
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg two_pos.le (hg i)) (hx' i))
    obtain ⟨T, hT⟩ := ih _ (by omega) (quarterStep L k g x) hx' rfl
    exact ⟨T + 1, by simpa only [Function.iterate_succ_apply] using hT⟩

/-! ## 2. Rest, noise, the date and the one-way glass -/

/-- State after `t` ticks of a law driven by inputs `y` (motors, noise, or both). -/
def drivenRun {S Y : Type*} (law : S → Y → S) (s₀ : S) (y : ℕ → Y) : ℕ → S
  | 0 => s₀
  | t + 1 => law (drivenRun law s₀ y t) (y t)

/-- **Held-Sky Rest (`W1`, reworded):** a law may depend on where the sky stands. Hold the sky anywhere,
and a world settled under it stays exactly as it is, ports included. -/
theorem heldSky_rest_fixed {Φ S V : Type*} (law : Φ → S → S) (obs : Φ → S → V) (rest : Φ → S)
    (h : ∀ φ, law φ (rest φ) = rest φ) (φ : Φ) (t : ℕ) :
    obs φ ((law φ)^[t] (rest φ)) = obs φ (rest φ) :=
  quiescentFixedPoint_iter (law φ) (obs φ) (rest φ) (h φ) t

/-- **The Year Closes, Some Day:** with the sky moving, no motors and no draws, a world of bounded whole numbers
must end in an exact round. The round can be far longer than any run, so this is a fact and not a test. -/
theorem undisturbedWorld_ends_in_a_round {S : Type*} [Finite S] (law : S → S) (s : S) :
    ∃ m n : ℕ, m < n ∧ law^[m] s = law^[n] s := by
  obtain ⟨m, n, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => law^[n] s
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨m, n, hlt, h⟩
  · exact ⟨n, m, hlt, h.symm⟩

/-- **Gated Noise Law (`W1`):** if chance acts only where something is already happening, a state with
no activity is a fixed point under every noise tape. -/
theorem gatedNoise_rest_fixed {S Ξ : Type*} (law : S → Ξ → S) (activity : S → ℕ)
    (hgate : ∀ s ξ, activity s = 0 → law s ξ = s) (s₀ : S) (h₀ : activity s₀ = 0)
    (tape : ℕ → Ξ) (t : ℕ) : drivenRun law s₀ tape t = s₀ := by
  induction t with
  | zero => rfl
  | succ n ih => rw [drivenRun, ih, hgate s₀ (tape n) h₀]

/-- **Planted Adversary:** noise that adds instead of multiplying moves the still world. -/
theorem ungatedNoise_refutes_rest :
    ∃ (tape : ℕ → ℤ) (t : ℕ), drivenRun (fun s ξ : ℤ => s + ξ) 0 tape t ≠ 0 :=
  ⟨fun _ => 1, 1, by simp [drivenRun]⟩

/-- **One-Way Glass Law:** bookkeeping the law never reads cannot change what happens. -/
theorem oneWayGlass_run {P G Y : Type*} (law : P → Y → P) (note : P → G → Y → G)
    (p : P) (g g' : G) (y : ℕ → Y) (t : ℕ) :
    (drivenRun (fun s u => (law s.1 u, note s.1 s.2 u)) (p, g) y t).1 =
      (drivenRun (fun s u => (law s.1 u, note s.1 s.2 u)) (p, g') y t).1 := by
  induction t with
  | zero => rfl
  | succ n ih => simp only [drivenRun, ih]

/-! ## 3. Refuse, never clip; whole-number shares; reactions; the ledger -/

/-- **Refused Deposit Law:** a full place hands the rest back; nothing is lost. -/
theorem refusedDeposit_bounds_and_conserved (cell cap give : ℤ)
    (hc : cell ≤ cap) (hg : 0 ≤ give) :
    let x := min give (cap - cell)
    0 ≤ x ∧ cell + x ≤ cap ∧ 0 ≤ give - x ∧ (cell + x) + (give - x) = cell + give := by
  intro x
  have h1 : x ≤ give := min_le_left _ _
  have h2 : x ≤ cap - cell := min_le_right _ _
  have h3 : 0 ≤ x := le_min hg (by linarith)
  exact ⟨h3, by linarith, by linarith, by ring⟩

/-- **Planted Adversary:** `min (cell + give) cap` destroys what does not fit. -/
theorem clippedDeposit_destroys_matter :
    ∃ cell cap give : ℤ, cell ≤ cap ∧ 0 ≤ give ∧ min (cell + give) cap < cell + give :=
  ⟨2, 2, 1, by norm_num, by norm_num, by norm_num⟩

/-- Whole-number share of a pile `S` for claim `d i`: all of it if every claim fits, else the claim's
proportion rounded down. What is left stays in the pile. -/
def floorGrant {N : ℕ} (S : ℕ) (d : Fin N → ℕ) (i : Fin N) : ℕ :=
  if ∑ j, d j ≤ S then d i else S * d i / ∑ j, d j

/-- **Fair Share Law:** nobody gets more than the claim, the pile never goes negative, and fewer units
are left over than there are claimants. -/
theorem floorGrant_bounds_and_leftover {N : ℕ} (S : ℕ) (d : Fin N → ℕ) :
    (∀ i, floorGrant S d i ≤ d i) ∧ ∑ i, floorGrant S d i ≤ S ∧
      (S < ∑ j, d j → S < ∑ i, floorGrant S d i + N) := by
  by_cases h : ∑ j, d j ≤ S
  · have hg : ∀ i, floorGrant S d i = d i := fun i => if_pos h
    refine ⟨fun i => (hg i).le, ?_, fun h' => absurd h (not_le.2 h')⟩
    rw [Finset.sum_congr rfl fun i _ => hg i]
    exact h
  · have hg : ∀ i, floorGrant S d i = S * d i / ∑ j, d j := fun i => if_neg h
    have hS : S < ∑ j, d j := not_le.1 h
    have hD : 0 < ∑ j, d j := lt_of_le_of_lt (Nat.zero_le S) hS
    have htot : ∑ i, S * d i = (∑ j, d j) * S := by rw [← Finset.mul_sum, mul_comm]
    refine ⟨fun i => ?_, ?_, fun _ => ?_⟩
    · rw [hg i]
      calc S * d i / ∑ j, d j ≤ (∑ j, d j) * d i / ∑ j, d j :=
            Nat.div_le_div_right (Nat.mul_le_mul_right _ hS.le)
        _ = d i := Nat.mul_div_cancel_left _ hD
    · refine Nat.le_of_mul_le_mul_left ?_ hD
      rw [← htot, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [hg i]; exact Nat.mul_div_le _ _
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hD
        exact lt_irrefl _ hD
      have hlt : ∑ i, S * d i < ∑ i : Fin N, (∑ j, d j) * (floorGrant S d i + 1) :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => by
          rw [hg i]; exact Nat.lt_mul_div_succ _ hD
      rw [htot, ← Finset.mul_sum, Finset.sum_add_distrib] at hlt
      have := Nat.lt_of_mul_lt_mul_left hlt
      simpa using this

/-- **Body-Blind Shares (`S_N`):** relabelling the bodies relabels the shares and nothing else. -/
theorem floorGrant_body_blind {N : ℕ} (σ : Equiv.Perm (Fin N)) (S : ℕ) (d : Fin N → ℕ) :
    floorGrant S (fun i => d (σ.symm i)) = fun i => floorGrant S d (σ.symm i) := by
  funext i
  unfold floorGrant
  rw [Equiv.sum_comp σ.symm d]

/-- First row served first. -/
def firstComeGrant (S : ℕ) (d : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![min S (d 0), min (S - min S (d 0)) (d 1)]

/-- **Planted Adversary:** serving rows in order gives two equal claimants unequal shares. -/
theorem firstComeGrant_refutes_body_blindness :
    ∃ (S : ℕ) (d : Fin 2 → ℕ),
      firstComeGrant S (fun i => d (Equiv.swap 0 1 i)) ≠
        fun i => firstComeGrant S d (Equiv.swap 0 1 i) :=
  ⟨3, ![3, 3], by decide⟩

/-- **Reaction Bookkeeping Law:** if every reaction column lies in the kernel of the conservation table
(`C * ν = 0`, one finite check at build time), no sequence of reactions can change a conserved total. -/
theorem reactionNetwork_conserves_totals {Q A R : Type*} [Fintype A] [Fintype R]
    (C : Matrix Q A ℤ) (ν : Matrix A R ℤ) (h : C * ν = 0) (x : A → ℤ) (ext : R → ℤ) :
    C.mulVec (x + ν.mulVec ext) = C.mulVec x := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, add_zero]

/-- **Ledger Law:** if each tick balances, the whole run balances. -/
theorem ledger_telescopes (stock flow : ℕ → ℤ) (h : ∀ t, stock (t + 1) = stock t + flow t) (T : ℕ) :
    stock T = stock 0 + ∑ t ∈ Finset.range T, flow t := by
  induction T with
  | zero => simp
  | succ n ih => rw [h, ih, Finset.sum_range_succ, add_assoc]

/-- **Blind Class of a Sparse Recount:** two opposite leaks pass a recount made only at the end. -/
theorem compensatingLeaks_escape_sparse_recount :
    ∃ leak : ℕ → ℤ, leak 0 ≠ 0 ∧ ∑ t ∈ Finset.range 2, leak t = 0 :=
  ⟨fun t => if t = 0 then 1 else -1, by norm_num, by simp [Finset.sum_range_succ]⟩

/-- **No Minted Nourishment:** if every unit paid left the food stock, no behaviour whatever can earn
more than was there plus what grew. -/
theorem noPrize_pay_le_food_ever_present (food grow pay : ℕ → ℤ)
    (h : ∀ t, food (t + 1) = food t + (grow t - pay t)) (hpos : ∀ t, 0 ≤ food t) (T : ℕ) :
    ∑ t ∈ Finset.range T, pay t ≤ food 0 + ∑ t ∈ Finset.range T, grow t := by
  have := ledger_telescopes food (fun t => grow t - pay t) h T
  rw [Finset.sum_sub_distrib] at this
  linarith [hpos T]

/-! ## 4. Symmetry: test the generators, certify the group -/

/-- Pairs (how the world is moved, how the motors are moved) that the law cannot notice. -/
def lawSymmetries {S Y : Type*} (law : S → Y → S) : Subgroup (Equiv.Perm S × Equiv.Perm Y) where
  carrier := {g | ∀ s y, law (g.1 s) (g.2 y) = g.1 (law s y)}
  mul_mem' := by
    intro a b ha hb s y
    simp only [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply]
    rw [ha, hb]
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro a ha s y
    apply a.1.injective
    rw [← ha]
    simp

/-- **Generator Law:** a quarter turn, one mirror and one unit shift that pass certify every rotation,
reflection and translation of the map. -/
theorem testedGenerators_certify_group {S Y : Type*} (law : S → Y → S)
    (G : Set (Equiv.Perm S × Equiv.Perm Y)) (hG : ∀ g ∈ G, g ∈ lawSymmetries law) :
    Subgroup.closure G ≤ lawSymmetries law :=
  (Subgroup.closure_le _).2 hG

/-- **Trajectory Law:** a one-tick symmetry is a symmetry of the whole run. -/
theorem lawSymmetries_run {S Y : Type*} (law : S → Y → S) (g : Equiv.Perm S × Equiv.Perm Y)
    (hg : g ∈ lawSymmetries law) (s₀ : S) (y : ℕ → Y) (t : ℕ) :
    drivenRun law (g.1 s₀) (fun n => g.2 (y n)) t = g.1 (drivenRun law s₀ y t) := by
  induction t with
  | zero => rfl
  | succ n ih => simp only [drivenRun, ih]; exact hg _ _

/-- What a law may see of a heap: property-weighted sums, never the substance's name. -/
def propertyRead {S P : ℕ} (prop : Fin S → Fin P → ℤ) (m : Fin S → ℤ) (p : Fin P) : ℤ :=
  ∑ s, m s * prop s p

/-- **Name-Blind Matter:** renumbering the substances, heap and property table together, changes
nothing a law can see. -/
theorem propertyRead_name_blind {S P : ℕ} (π : Equiv.Perm (Fin S))
    (prop : Fin S → Fin P → ℤ) (m : Fin S → ℤ) :
    propertyRead (fun s => prop (π.symm s)) (fun s => m (π.symm s)) = propertyRead prop m := by
  funext p
  exact Equiv.sum_comp π.symm fun s => m s * prop s p

/-- **Planted Adversary:** a recipe keyed on substance number 0 notices the renumbering. -/
theorem recipeByName_refutes_name_blindness :
    ∃ (π : Equiv.Perm (Fin 2)) (m : Fin 2 → ℤ),
      (if 0 < m (π.symm 0) then (1 : ℤ) else 0) ≠ if 0 < m 0 then 1 else 0 :=
  ⟨Equiv.swap 0 1, ![1, 0], by decide⟩

/-- **Light-Cone Law:** if one tick reads no farther than `ρ`, then `t` ticks read no farther than
`ρ * t`: no global flags, no action at a distance. -/
theorem localLaw_lightCone {V A : Type*} (dist : V → V → ℕ) (hself : ∀ v, dist v v = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) (ρ : ℕ) (law : (V → A) → V → A)
    (hloc : ∀ (u u' : V → A) (v : V), (∀ w, dist v w ≤ ρ → u w = u' w) → law u v = law u' v)
    (t : ℕ) (u u' : V → A) (v : V) (h : ∀ w, dist v w ≤ ρ * t → u w = u' w) :
    law^[t] u v = law^[t] u' v := by
  induction t generalizing v with
  | zero => exact h v (by rw [hself]; exact Nat.zero_le _)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hloc _ _ v fun w hw => ih w fun x hx => h x ?_
    calc dist v x ≤ dist v w + dist w x := htri v w x
      _ ≤ ρ + ρ * n := Nat.add_le_add hw hx
      _ = ρ * (n + 1) := by ring

/-! ## 5. Measures that noise cannot pass -/

/-- **The Right Null for a Newborn (`W5`):** averaged over all wirings, a motor vector's payoff depends
only on its pattern of strengths, for any payoff rule at all, linear or not. -/
theorem orbitMean_depends_only_on_pattern {K : ℕ} (R : (Fin K → ℝ) → ℝ) (y : Fin K → ℝ)
    (τ : Equiv.Perm (Fin K)) :
    ∑ σ : Equiv.Perm (Fin K), R (permVec σ (permVec τ y)) =
      ∑ σ : Equiv.Perm (Fin K), R (permVec σ y) :=
  Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

/-- **Rank Test Validity:** among `m` interchangeable scores (the real pairing and its shuffles) at most
`k` can rank in the top `k`, ties counted against us; so a top-`k` claim is false at most `k / m` of the
time, whatever the score is. -/
theorem rankTest_false_alarm_card_le {m : ℕ} (f : Fin m → ℝ) (k : ℕ) :
    (Finset.univ.filter fun i =>
      (Finset.univ.filter fun j => f i ≤ f j).card ≤ k).card ≤ k := by
  set A := Finset.univ.filter fun i => (Finset.univ.filter fun j => f i ≤ f j).card ≤ k with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image A f hne
    have hsub : A ⊆ Finset.univ.filter fun j => f i₀ ≤ f j := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hmin j hj⟩
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.1 hi₀).2

/-- **Life Swap:** trade whole motor streams between paired lives (`τ` undoes itself). Trading again flips
the sign of real minus ghost; so if motors ignore the senses, and the two dealings are equally likely, the
sign is a fair coin. -/
theorem lifeSwap_flips_sign {I Y : Type*} (score : (I → Y) → ℝ) (τ : I → I) (hτ : ∀ i, τ (τ i) = i)
    (y : I → Y) :
    score (fun i => y (τ i)) - score (fun i => y (τ (τ i))) =
      -(score y - score fun i => y (τ i)) := by
  simp only [hτ]
  ring

/-- Chance that a bettor's wealth, now `w`, ever reaches `C` within `n` more fair signs, the stake each
time chosen from the past `h`. -/
noncomputable def everReaches (C : ℝ) (stake : List Bool → ℝ) : ℕ → List Bool → ℝ → ℝ
  | 0, _, w => if C ≤ w then 1 else 0
  | n + 1, h, w => if C ≤ w then 1 else
      (everReaches C stake n (true :: h) (w * (1 + stake h)) +
        everReaches C stake n (false :: h) (w * (1 - stake h))) / 2

/-- **Look As Often As You Like:** if real and yoked blocks are interchangeable, betting on the sign of
their difference reaches wealth `C` at any time with chance at most `w / C`. -/
theorem everReaches_le (C : ℝ) (hC : 0 < C) (stake : List Bool → ℝ)
    (hs : ∀ h, 0 ≤ stake h ∧ stake h ≤ 1) (n : ℕ) (h : List Bool) (w : ℝ) (hw : 0 ≤ w) :
    everReaches C stake n h w ≤ w / C := by
  induction n generalizing h w with
  | zero =>
    unfold everReaches
    split_ifs with hc
    · rwa [le_div_iff₀ hC, one_mul]
    · exact div_nonneg hw hC.le
  | succ n ih =>
    unfold everReaches
    split_ifs with hc
    · rwa [le_div_iff₀ hC, one_mul]
    · have h1 := ih (true :: h) (w * (1 + stake h)) (mul_nonneg hw (by linarith [(hs h).1]))
      have h2 := ih (false :: h) (w * (1 - stake h)) (mul_nonneg hw (by linarith [(hs h).2]))
      have h3 : w * (1 + stake h) / C + w * (1 - stake h) / C = 2 * (w / C) := by ring
      linarith

/-- **The Wind Is the Experimenter:** when a fair coin in the physics decides whether each call carries,
the carried-minus-faded contrast averages to the true total effect, whatever else differs between the
occasions. -/
theorem windLottery_measures_total_effect {n : ℕ} (carried faded : Fin n → ℝ) :
    ∑ z : Fin n → Bool, ∑ i, (if z i then carried i else -faded i) * 2 =
      (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, (carried i - faded i) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z => Function.update z i (!z i)
      invFun := fun z => Function.update z i (!z i)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have hflip : ∑ z : Fin n → Bool, (if z i then carried i else -faded i) =
      ∑ z : Fin n → Bool, (if z i then -faded i else carried i) :=
    Fintype.sum_equiv flip _ _ fun z => by
      simp only [flip, Equiv.coe_fn_mk, Function.update_self]
      cases z i <;> simp
  have hsum : ∑ z : Fin n → Bool, (if z i then carried i else -faded i) +
      ∑ z : Fin n → Bool, (if z i then -faded i else carried i) =
        (Fintype.card (Fin n → Bool) : ℝ) * (carried i - faded i) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => carried i - faded i)]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro z _
      cases z i <;> simp <;> ring
  rw [← Finset.sum_mul]
  linarith

/-- `Makeable N E d f`: given natural forms `N` and recorded making events `E out ins means` (`means` are
the made things the event could not have done without), form `f` can be had with chains of necessary
made means no longer than `d`. The depth of `f` is the least such `d`. -/
inductive Makeable {F : Type*} (N : Set F) (E : F → Set F → Set F → Prop) : ℕ → F → Prop
  | natural {d : ℕ} {f : F} : f ∈ N → Makeable N E d f
  | byHand {d : ℕ} {f : F} {ins : Set F} :
      E f ins ∅ → (∀ x ∈ ins, Makeable N E d x) → Makeable N E d f
  | byMeans {d : ℕ} {f : F} {ins means : Set F} :
      E f ins means → (∀ x ∈ ins, Makeable N E (d + 1) x) → (∀ x ∈ means, Makeable N E d x) →
        Makeable N E (d + 1) f

/-- **Depth Cannot Be Pumped:** more events, however many and however random, can only show a form to be
cheaper than it looked, never deeper. -/
theorem makeable_mono_events {F : Type*} {N N' : Set F} {E E' : F → Set F → Set F → Prop}
    (hN : N ⊆ N') (hE : ∀ f i m, E f i m → E' f i m) {d : ℕ} {f : F} (h : Makeable N E d f) :
    Makeable N' E' d f := by
  induction h with
  | natural hf => exact .natural (hN hf)
  | byHand he _ ih => exact .byHand (hE _ _ _ he) ih
  | byMeans he _ _ ih1 ih2 => exact .byMeans (hE _ _ _ he) ih1 ih2

/-! ## 6. One switch is enough -/

/-- Networks of one kind of switch: an input line, the supply, or a switch that passes `p` unless `c`
holds it open. -/
inductive Switches (n : ℕ)
  | line (i : Fin n)
  | supply
  | gate (p c : Switches n)

/-- What comes out for inputs `x`. -/
def Switches.out {n : ℕ} (x : Fin n → Bool) : Switches n → Bool
  | .line i => x i
  | .supply => true
  | .gate p c => p.out x && !c.out x

/-- **One Switch Is Enough:** some network of this one switch computes any given truth table, so nothing
in the laws of logic closes the top of the ladder. -/
theorem switches_compute_everything {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ s : Switches n, ∀ x, s.out x = f x := by
  let C : Set ((Fin n → Bool) → Bool) := {g | ∃ s : Switches n, ∀ x, s.out x = g x}
  have hnot : ∀ g ∈ C, (fun x => !g x) ∈ C := fun g ⟨s, hs⟩ =>
    ⟨.gate .supply s, fun x => by simp [Switches.out, hs]⟩
  have hand : ∀ g ∈ C, ∀ h ∈ C, (fun x => g x && h x) ∈ C := fun g ⟨s, hs⟩ h ⟨t, ht⟩ =>
    ⟨.gate s (.gate .supply t), fun x => by simp [Switches.out, hs, ht]⟩
  have hmatch : ∀ (a : Fin n → Bool) (T : Finset (Fin n)),
      (fun x : Fin n → Bool => decide (∀ i ∈ T, x i = a i)) ∈ C := by
    intro a T
    induction T using Finset.induction_on with
    | empty => exact ⟨.supply, fun x => by simp [Switches.out]⟩
    | insert i T _ ih =>
      have hi : (fun x : Fin n → Bool => x i == a i) ∈ C := by
        cases h : a i
        · exact ⟨.gate .supply (.line i), fun x => by simp [Switches.out]⟩
        · exact ⟨.line i, fun x => by simp [Switches.out]⟩
      obtain ⟨s, hs⟩ := hand _ hi _ ih
      exact ⟨s, fun x => by rw [hs]; simp [Bool.beq_eq_decide_eq]⟩
  have hmem : ∀ S : Finset (Fin n → Bool), (fun x => decide (x ∈ S)) ∈ C := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨.gate .supply .supply, fun x => by simp [Switches.out]⟩
    | insert a S _ ih =>
      obtain ⟨s, hs⟩ := hnot _ (hand _ (hnot _ (hmatch a Finset.univ)) _ (hnot _ ih))
      exact ⟨s, fun x => by rw [hs]; simp [Finset.mem_insert, funext_iff]⟩
  obtain ⟨s, hs⟩ := hmem (Finset.univ.filter fun x => f x = true)
  exact ⟨s, fun x => by rw [hs]; simp⟩

/-- **Two Crossed Switches Remember:** with one tick of delay each holds the other as it is. -/
theorem crossedSwitches_hold_a_bit (q : Bool) :
    (fun s : Bool × Bool => (true && !s.2, true && !s.1)) (q, !q) = (q, !q) := by
  cases q <;> rfl

/-! ## 7. Grading a swap when lives end because of what was eaten -/

/-- Real minus ghost for two lives that trade motor streams, counted only while all four bodies live: each
stream at its own birthplace and each at the other's. `eats p y` is the intake and `lives p y` whether the body
born at `p` with stream `y` is still alive. -/
noncomputable def fourAliveGain {P Y : Type*} (eats : P → Y → ℝ) (lives : P → Y → Prop) (p q : P) (y z : Y) :
    ℝ :=
  open Classical in
  if lives p y ∧ lives q z ∧ lives p z ∧ lives q y then eats p y + eats q z - (eats p z + eats q y) else 0

/-- **All Four Alive:** the condition does not change when the streams trade places, so the gain only changes
sign. Streams that ignore the senses are as likely dealt one way as the other: a fair coin, at every age. -/
theorem fourAliveGain_flips_sign {P Y : Type*} (eats : P → Y → ℝ) (lives : P → Y → Prop) (p q : P) (y z : Y) :
    fourAliveGain eats lives p q z y = -fourAliveGain eats lives p q y z := by
  classical
  unfold fourAliveGain
  by_cases h : lives p y ∧ lives q z ∧ lives p z ∧ lives q y
  · have h' : lives p z ∧ lives q y ∧ lives p y ∧ lives q z := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    rw [if_pos h, if_pos h']
    ring
  · have h' : ¬(lives p z ∧ lives q y ∧ lives p y ∧ lives q z) := fun k => h ⟨k.2.2.1, k.2.2.2, k.1, k.2.1⟩
    rw [if_neg h, if_neg h', neg_zero]

/-- **Planted Adversary (recorded lives):** counting only lives that really survived favors the real run. Two
blind streams, two places, all four pairings equally likely: every dealing that is counted reads a gain. -/
theorem recordedLives_refute_fair_coin :
    ∃ eats : Bool → Bool → ℤ, ∃ lives : Bool → Bool → Prop,
      (∀ p y, lives p y ↔ 0 < eats p y) ∧
      (lives false false ∧ lives true true ∧ 0 < eats false false + eats true true - (eats false true + eats true false)) ∧
      ¬(lives false true ∧ lives true false) :=
  ⟨fun p y => if p = y then 1 else 0, fun p y => p = y, by decide, by decide, by decide⟩

end Physis.Developmental

