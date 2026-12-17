import TetraStereo.Combinatorics.FourLawQDilation

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

theorem row_cost (L : List (ZMod p)) (hl : L.length ≤ 3) :
    Test 3 (fun d w => Mirror.row w d L) := by
  have a := at_offsets L hl
  refine ⟨fun d => (a.cost d).add (a.cost (-d)),?_⟩
  intro d i u w
  simp only [Mirror.row,a.move,neg_mul]

theorem constant_rows (hp : Odd p) (t : Tie6 x y)
    (all : ∀ d L, Mirror.row x d L = Mirror.row x 1 L) :
    x ∈ views y := by
  refine Mirror.one_row hp (a := 1) (b := 1) (fun L hl => ?_)
  let g : Signal p := fun d w => Mirror.row w d L - Mirror.row x 1 L
  have cost : Test 3 g := (row_cost L hl).sub (Select.fixed _)
  have z : ∑ d, g d y * g d y = 0 := by
    rw [← six_sum t (cost.mul cost) le_rfl]
    exact sum_eq_zero fun d _ => by simp only [g,all d L,sub_self,mul_zero]
  have e := (sum_eq_zero_iff_of_nonneg (fun d _ => mul_self_nonneg (g d y))).mp z 1 (mem_univ _)
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp e)).symm

theorem aligned_safe (hp : Odd p) (hq : ((p-1)/2).Prime) (large : 7 ≤ p)
    (t : Tie6 x y) : x ∈ views y := by
  by_cases s : Selectable x
  · exact aligned_six hp t s
  exact constant_rows hp t (row_of_center hp hq large ((failure_iff_center hq large).mp s))

/-- Unrestricted within the safe primes. No selector hypothesis. -/
theorem safe_six (hq : ((p-1)/2).Prime) : orderAt p ≤ 6 := by
  apply cutoff.mpr
  by_cases large : 7 ≤ p
  · have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    intro v w eq
    rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with h|h
    · exact aligned_safe hp hq large ⟨h,no_tie hp _,eq⟩
    have fy : flip w ∈ views w := by
      apply has_view.mpr
      refine ⟨0,1,Or.inr ?_⟩
      funext i;simp [flip,step]
    have e := aligned_safe hp hq large (x := v) (y := flip w)
      ⟨h,no_tie hp _,eq.trans (view_eq fy 6).symm⟩
    exact (cutoff (n := p) (k := orderAt p)).mp le_rfl v w
      ((view_eq e _).trans (view_eq fy _))
  exact minority_bound (by decide) (by decide) (by omega)

/-- The best uniform bound over this entire arithmetic family is six. -/
theorem safe_optimal (b : ℕ) :
    (∀ r : ℕ, ∀ [Fact r.Prime], ((r-1)/2).Prime → orderAt r ≤ b) ↔ 6 ≤ b := by
  constructor
  · intro all
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    have e := all 11 (by decide)
    rwa [eleven] at e
  exact fun h _ _ hq => (safe_six hq).trans h

assert_kernel_only safe_six
assert_kernel_only safe_optimal
#print axioms safe_optimal

end Fold
end Spectral

end Law

end
end TetraStereo.Four
