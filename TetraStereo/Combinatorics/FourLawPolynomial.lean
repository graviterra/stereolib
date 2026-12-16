import TetraStereo.Combinatorics.FourLawEuler
import TetraStereo.Combinatorics.FourLawCutoff

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Polynomial

def histogram (x y : ZMod n → Bool) : ℝ[X] :=
  ∑ r ∈ frames n, X ^ agree x (view y r)

def gap (x y : ZMod n → Bool) : ℝ[X] :=
  histogram x x + histogram y y - (histogram x y + histogram y x)

def test (j : ℕ) : ℝ[X] →+ ℝ :=
  AddMonoidHom.mk' (fun f => (euler^[j] f).eval 1) (fun p q => by
    have a : euler^[j] (p+q) = euler^[j] p + euler^[j] q := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply',ih,map_add]
    simp only [a,eval_add])

theorem test_hist (x y : ZMod n → Bool) :
    test k (histogram x y) = (moment k x y : ℝ) := by
  rw [histogram,map_sum,moment,Nat.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Nat.cast_pow]
  exact euler_pow _ _

theorem test_gap : test k (gap w v) = 0 ↔ Tie k w v := by
  rw [gap,map_sub,map_add,map_add,test_hist,test_hist,test_hist,test_hist,
    sub_eq_zero,← Nat.cast_add,← Nat.cast_add,Nat.cast_inj]
  rfl

theorem contact : scans k w = scans k v ↔
    gap w v = 0 ∨ k < (gap w v).rootMultiplicity 1 := by
  rw [← zero_test]
  constructor
  · exact fun h j e => test_gap.mpr (moment_law.mpr (project_scans e h))
  exact fun h => moment_law.mp (test_gap.mp (h k le_rfl))

theorem gap_zero : gap w v = 0 ↔ w ∈ views v := by
  constructor
  · exact fun h => cap n w v (contact.mpr (.inl h))
  intro h
  exact (contact.mp (view_eq h ((gap w v).rootMultiplicity 1))).resolve_right (lt_irrefl _)

/-- The zero polynomial contributes zero. For all other pairs, the root
    multiplicity at one is exactly the first separating order. -/
def depth (x y : ZMod n → Bool) : ℕ := (gap x y).rootMultiplicity 1

theorem depth_law (h : w ∉ views v) :
    record k w = record k v ↔ k < depth w v := by
  rw [complete_record,contact,or_iff_right (mt gap_zero.mp h)]
  rfl

theorem depth_le (x y : ZMod n → Bool) : depth x y ≤ orderAt n := by
  by_cases h : x ∈ views y
  · simp [depth,gap_zero.mpr h]
  exact le_of_not_gt fun bad => h ((exact_order.mp le_rfl x y).mp ((depth_law h).mpr bad))

theorem max_contact (n : ℕ) [NeZero n] :
    orderAt n = (univ : Finset (ZMod n → Bool)).sup fun x =>
      (univ : Finset (ZMod n → Bool)).sup (depth x) := by
  refine le_antisymm (cutoff.mpr ?_) (Finset.sup_le fun x _ => Finset.sup_le fun y _ => depth_le x y)
  intro x y e
  by_contra h
  have z := (depth_law h).mp (complete_record.mpr e)
  have b := le_sup (f := fun x : ZMod n → Bool => univ.sup (depth x)) (mem_univ x)
  exact z.not_ge ((le_sup (f := depth x) (mem_univ y)).trans b)

assert_kernel_only depth_law
assert_kernel_only max_contact

end Law

end
end TetraStereo.Four
