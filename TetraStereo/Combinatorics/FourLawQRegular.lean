import TetraStereo.Combinatorics.FourLawQData

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Multiplier
open Select
open scoped Classical
variable {n : ℕ} [NeZero n]

variable [Fact p.Prime] {x : ZMod p → Bool}

theorem regular_of_flat (flat : Fold.Flat x) :
    ∃ h, 2*h ≤ p ∧ Regular (bits x) h (hits x 1) := by
  let h := (hits x 0 - hits x 1).toNat
  obtain ⟨lo,hi⟩ := range_hits x
  have eh : (h:ℤ) = hits x 0 - hits x 1 := Int.toNat_of_nonneg lo
  refine ⟨h,by omega,?_⟩
  apply AddMonoidAlgebra.ext
  intro i
  change _ = ((h:ℤ) • (1:R p)) i + (hits x 1 • allSites p) i
  rw [scale_at,scale_at,all_at,mul_one,AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.single_apply]
  have e : (bits x * move (-1) (bits x)) i = hits x i := by
    simp only [conv,move_neg,neg_add_rev,neg_neg,sub_eq_neg_add,hits]
  rw [e]
  by_cases g : i = 0
  · subst i;rw [if_pos rfl,mul_one,eh,sub_add_cancel]
  simp [Ne.symm g,flat_hits flat g]

theorem shift_square (hp : Odd p) (hq : ((p-1)/2).Prime)
    (flat : Fold.Flat x) (t : Dir p) :
    ∃ g, ∀ i, x (i * (t^2).val) = x (i-g) := by
  obtain ⟨h,small,reg⟩ := regular_of_flat flat
  obtain ⟨g,hg⟩ := reg.matching (safe_powers hp hq (by have := hq.two_le;omega)) t⁻¹
  refine ⟨g,fun i => ?_⟩
  have e := hg i
  rw [move_at,← inv_pow,inv_inv] at e
  simp only [bits,bundle_at] at e
  cases a : x (i * (t^2).val) <;> cases b : x (i-g) <;>
    first | rfl | (simp only [a,b] at e;norm_num at e)

assert_kernel_only shift_square

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
