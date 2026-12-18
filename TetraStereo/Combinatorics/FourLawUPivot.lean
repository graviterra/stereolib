import TetraStereo.Combinatorics.FourLawUForm

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}
variable {I : Type} [Fintype I] [DecidableEq I] {M : Table I}

def cut (M : Table I) (i : I) : Table I :=
  fun a b => M a b - M i a * M i b / M i i

omit [Fintype I] [DecidableEq I] in
theorem cut_symm (s : symmetric M) (i : I) : symmetric (cut M i) :=
  fun a b => by rw [cut,cut,s a b,mul_comm (M i a)]

omit [DecidableEq I] in
theorem complete (M : Table I) (v : I → ℝ) (i : I) :
    form (cut M i) v = form M v - row M i v ^ 2 / (M i i:ℝ) := by
  have c (j) : row (cut M i) j v =
      row M j v - (M i j:ℝ) * row M i v / (M i i:ℝ) := by
    unfold row
    rw [mul_sum,sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [cut,Rat.cast_sub,Rat.cast_div,Rat.cast_mul]
    ring
  unfold form
  simp_rw [c,mul_sub]
  rw [sum_sub_distrib,sq]
  congr 1
  conv_rhs => lhs;lhs;unfold row
  rw [sum_mul,sum_div]
  exact sum_congr rfl fun j _ => by ring

theorem pivot (s : symmetric M) (i : I) (neg : M i i < 0) :
    hasPositive M ↔ hasPositive (cut M i) := by
  have a : (M i i:ℝ) < 0 := by exact_mod_cast neg
  constructor
  · rintro ⟨v,b⟩
    refine ⟨v,?_⟩
    rw [complete]
    exact sub_pos.mpr ((div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) a.le).trans_lt b)
  rintro ⟨v,b⟩
  refine ⟨bump v i (-row M i v / (M i i:ℝ)),?_⟩
  rw [change_form s]
  rw [complete] at b
  convert b using 1
  have ne := a.ne
  field_simp
  ring

assert_kernel_only pivot

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
