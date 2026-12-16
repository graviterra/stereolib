import TetraStereo.Combinatorics.FourDifference

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Eleven
def dark : ZMod 11 → Bool := fun _ => false
def x := (put 0 (put 1 (put 2 (put 3 (put 6 dark)))))
def y := (put 0 (put 1 (put 2 (put 3 (put 7 dark)))))

private theorem move {f : Scalar 11} (s : Stable f) {u v : ZMod 11 → Bool} (a d : ℕ)
    (h : d.Coprime 11) (e : ∀ i, u i = v (a+i*d)) : f u = f v := by
  have t : u = step a (ZMod.unitOfCoprime d h) v := funext e
  rw [t,s.affine]

/-- All proper subsets of the two five-sets can be paired by cardinality
    and affine equivalence. The common subsets cancel automatically. -/
theorem fourth {f : Scalar 11} (hf : Order raw 4 f) (stable : Stable f) :
    f x = f y := by
  have a := fifth 0 1 2 3 6 hf dark
  have b := fifth 0 1 2 3 7 hf dark
  have z (i : ZMod 11) : unset i dark = dark := by funext j; simp [unset,dark]
  simp only [diff,z] at a b
  have m0 : f (unset 0 (unset 1 (unset 2 (unset 3 (put 6 dark))))) =
      f (unset 0 (unset 1 (unset 2 (unset 3 (put 7 dark))))) := move stable 0 3 (by decide) (by decide)
  have m1 : f (put 0 (unset 1 (unset 2 (unset 3 (put 6 dark))))) =
      f (put 0 (unset 1 (unset 2 (unset 3 (put 7 dark))))) := move stable 0 3 (by decide) (by decide)
  have m2 : f (unset 0 (put 1 (unset 2 (unset 3 (put 6 dark))))) =
      f (unset 0 (put 1 (unset 2 (unset 3 (put 7 dark))))) := move stable 2 10 (by decide) (by decide)
  have m4 : f (unset 0 (unset 1 (put 2 (unset 3 (put 6 dark))))) =
      f (unset 0 (unset 1 (put 2 (unset 3 (put 7 dark))))) := move stable 4 7 (by decide) (by decide)
  have m8 : f (unset 0 (unset 1 (unset 2 (put 3 (put 6 dark))))) =
      f (unset 0 (unset 1 (unset 2 (put 3 (put 7 dark))))) := move stable 0 6 (by decide) (by decide)
  have m3 : f (put 0 (put 1 (unset 2 (unset 3 (put 6 dark))))) =
      f (put 0 (unset 1 (unset 2 (put 3 (put 7 dark))))) := move stable 0 3 (by decide) (by decide)
  have m5 : f (put 0 (unset 1 (put 2 (unset 3 (put 6 dark))))) =
      f (put 0 (put 1 (unset 2 (unset 3 (put 7 dark))))) := move stable 7 8 (by decide) (by decide)
  have m9 : f (put 0 (unset 1 (unset 2 (put 3 (put 6 dark))))) =
      f (unset 0 (put 1 (put 2 (unset 3 (put 7 dark))))) := move stable 1 2 (by decide) (by decide)
  have m6 : f (unset 0 (put 1 (put 2 (unset 3 (put 6 dark))))) =
      f (put 0 (unset 1 (put 2 (unset 3 (put 7 dark))))) := move stable 4 7 (by decide) (by decide)
  have m10 : f (unset 0 (put 1 (unset 2 (put 3 (put 6 dark))))) =
      f (unset 0 (put 1 (unset 2 (put 3 (put 7 dark))))) := move stable 10 8 (by decide) (by decide)
  have m12 : f (unset 0 (unset 1 (put 2 (put 3 (put 6 dark))))) =
      f (unset 0 (unset 1 (put 2 (put 3 (put 7 dark))))) := move stable 4 7 (by decide) (by decide)
  have m7 : f (put 0 (put 1 (put 2 (unset 3 (put 6 dark))))) =
      f (put 0 (put 1 (put 2 (unset 3 (put 7 dark))))) := move stable 2 10 (by decide) (by decide)
  have m11 : f (put 0 (put 1 (unset 2 (put 3 (put 6 dark))))) =
      f (unset 0 (put 1 (put 2 (put 3 (put 7 dark))))) := move stable 1 2 (by decide) (by decide)
  have m13 : f (put 0 (unset 1 (put 2 (put 3 (put 6 dark))))) =
      f (put 0 (put 1 (unset 2 (put 3 (put 7 dark))))) := move stable 0 6 (by decide) (by decide)
  have m14 : f (unset 0 (put 1 (put 2 (put 3 (put 6 dark))))) =
      f (put 0 (unset 1 (put 2 (put 3 (put 7 dark))))) := move stable 4 7 (by decide) (by decide)
  rw [m0,m1,m2,m4,m8,m3,m5,m9,m6,m10,m12,m7,m11,m13,m14] at a
  unfold x y
  linarith only [a,b]

theorem equal_four : fourBits x = fourBits y :=
  scalar_iff.mpr (fun _ => fourth)

theorem sizes : (ones x).card = 5 ∧ (ones y).card = 5 := by decide

assert_kernel_only equal_four
end Eleven

end
end TetraStereo.Four
