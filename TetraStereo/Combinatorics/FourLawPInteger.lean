import TetraStereo.Combinatorics.FourLawPEight

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Select
variable {x y : ZMod n → Bool} {k l : ℕ}

/-- Integer correlation at displacement j*d, indexed in the same way as read. -/
def signedPair (x : ZMod n → Bool) (j d : ZMod n) : ℤ :=
  ∑ i, (if x (i*d) then (1:ℤ) else -1) * (if x ((i+j)*d) then (1:ℤ) else -1)

theorem signed_read (x : ZMod n → Bool) (d : (ZMod n)ˣ) (j : ZMod n) :
    (signedPair x j d : ℝ) = read [0,j] d x := by
  simp [signedPair,read,feature,trans,product,orient,step,spin,Int.cast_sum]

/-- Verification uses exact integers, without a numerical rank tolerance. -/
theorem certificate (A : ℤ) (B : ZMod n → ℤ) (D : ℤ) (hD : D ≠ 0)
    (a b : (ZMod n)ˣ) (hab : a ≠ b)
    (h : ∀ d : ZMod n, d ≠ 0 → A + ∑ j, B j * signedPair x j d =
      (if d = a.val then D else 0) + (if d = b.val then D else 0))
    (nonzero : ∀ d : (ZMod n)ˣ, d.val ≠ 0) : Selectable x := by
  refine ⟨A / (D:ℝ),fun j => B j / (D:ℝ),a,b,hab,fun d => ?_⟩
  have r := congrArg (Int.cast (R := ℝ)) (h d (nonzero d))
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,signed_read,apply_ite (Int.cast (R := ℝ)),Int.cast_zero,
    Units.val_inj] at r
  have nz : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  unfold selector
  simp_rw [div_mul_eq_mul_div,← sum_div,← add_div]
  rw [r,add_div]
  simp [ite_div,div_self nz]

assert_kernel_only certificate

end Select

end Spectral

end Law

end
end TetraStereo.Four
