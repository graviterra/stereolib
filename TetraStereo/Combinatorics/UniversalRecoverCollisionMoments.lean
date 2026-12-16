import TetraStereo.Combinatorics.UniversalRecoverCollisionBlocks
import Mathlib.Algebra.BigOperators.Fin

/-! # The blocks share second moments modulo 5 but differ modulo 7 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision
open Finset

private def hits (w : ℕ → Bool) (p i : ℕ) :=
  ((range 245).filter fun j => w j = true ∧ j % p = i).card

private theorem blockCount (w : ℕ → Bool) (p : ℕ) (i : Fin p) :
    counts (Defect.register 245 w) p i = hits w p i.val := by
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · exact fun j hj => mem_filter.mpr ⟨mem_range.mpr j.val_lt,(mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ eq => ZMod.val_injective 245 eq
  intro j hj
  obtain ⟨r,b⟩ := mem_filter.mp hj
  have e : (j : ZMod 245).val = j := ZMod.val_natCast_of_lt (mem_range.mp r)
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa [Defect.register,e]⟩,e⟩

private theorem sumFive (w : ℕ → Bool) :
    mom (Defect.register 245 w) 5 = rowSize w 0 ^ 2 + (rowSize w 1 ^ 2 +
      (rowSize w 2 ^ 2 + (rowSize w 3 ^ 2 + rowSize w 4 ^ 2))) := by
  simp only [mom,Fin.sum_univ_succ,blockCount,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem momFive_x : mom (Defect.register 245 x) 5 = 827 := by
  obtain ⟨a,b,c,d,e⟩ := rows_x
  rw [sumFive,a,b,c,d,e]
  decide

theorem momFive_y : mom (Defect.register 245 y) 5 = 827 := by
  obtain ⟨a,b,c,d,e⟩ := rows_y
  rw [sumFive,a,b,c,d,e]
  decide

private theorem sumSeven (w : ℕ → Bool) :
    mom (Defect.register 245 w) 7 = hits w 7 0 ^ 2 + (hits w 7 1 ^ 2 +
      (hits w 7 2 ^ 2 + (hits w 7 3 ^ 2 + (hits w 7 4 ^ 2 +
      (hits w 7 5 ^ 2 + hits w 7 6 ^ 2))))) := by
  simp only [mom,Fin.sum_univ_succ,blockCount,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem momSeven_x : mom (Defect.register 245 x) 7 = 241 := by
  rw [sumSeven]
  decide

theorem momSeven_y : mom (Defect.register 245 y) 7 = 509 := by
  rw [sumSeven]
  decide

assert_kernel_only momFive_x
assert_kernel_only momFive_y
assert_kernel_only momSeven_x
assert_kernel_only momSeven_y
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision
