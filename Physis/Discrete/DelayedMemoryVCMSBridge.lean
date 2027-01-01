import Mathlib
import Physis.Discrete.VCMSBoundedTableLaws

/-! Private-hold (`PHYSIS` Track 2) bounded-table/table pointer-table bridge split out of
`TheiaDelayedMemory.lean` so `TheiaDelayedMemory` remains 100% pure `Mathlib` +
`TopologicalOrganismRev3Laws` with zero `VCMS`/table dependencies. -/
namespace Physis.Discrete.DelayedMemoryVCMSBridge

/-- A carry test against K followed by byte doubling and little-endian fetch.
Addresses are offsets in a fixed in-range table window. -/
def fetchDW (table : ℕ → Fin 256) (addr : ℕ) : ℕ :=
  (table addr).val + 256 * (table (addr+1)).val

theorem guarded_dispatch {S : Type} (K : ℕ) (hk : K ≤ 64)
    (table : ℕ → Fin 256) (base : ℕ) (jump : ℕ → S → S) (wall : S → S)
    (mux : ℕ → S → S)
    (entry : ∀ i : Fin K, ∀ s, mux i.val s = jump (fetchDW table (base + 2*i.val)) s)
    (outside : ∀ i s, ¬ i < K → mux i s = wall s) (idx : ℕ) (s : S) :
    (if idx < K then jump (fetchDW table (base + (2*idx)%256)) s else wall s) =
      mux idx s := by
  apply Physis.Discrete.VCMSBoundedTableLaws.VCD_06_bounded_pointer_table_auto_extraction_soundness_under_verified_prefix_bound
    K (fun i => jump (fetchDW table (base + 2*i.val))) wall
    (fun i x => if i < K then jump (fetchDW table (base + (2*i)%256)) x else wall x)
    _ mux entry outside idx s
  intro i x
  by_cases h : i < K
  · simp [h, Nat.mod_eq_of_lt (show 2*i < 256 by omega)]
  · simp [h]

end Physis.Discrete.DelayedMemoryVCMSBridge
