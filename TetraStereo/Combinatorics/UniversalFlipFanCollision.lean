import TetraStereo.Combinatorics.UniversalFlipFanMotion

/-!
# A forced collision at a shared flattening threshold

The squared norm of the difference between diagonal sums in a fan
cell is exactly the remaining slack in its flattening inequality.
At equality the common base uniquely determines the tip.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip

variable {s k : ℝ}

theorem Fits.slack {q : Pose} (a : Fits s k q) :
    ‖q 0 + q 1 - (q 2 + q 3)‖^2 = 4-s-k := by
  obtain ⟨ab,ac,bc,ax,bx,cx⟩ := a
  unfold lengths at ab ac bc ax bx cx
  have d := FlipPlane.diagonal_sum (q 0) (q 2) (q 1) (q 3)
  rw [norm_sub_rev (q 2) (q 1),norm_sub_rev (q 3) (q 0)] at d
  linarith only [d,ab,ac,bc,ax,bx,cx]

theorem Fits.flat_tip {q : Pose} (a : Fits s k q) (flat : s = 4-k) :
    q 0 + q 1 = q 2 + q 3 := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [a.slack]
  linarith only [flat]

theorem flat_equal {J : Type} {p : (Fin 3 ⊕ J) → V} {i j : J}
    (a : Fits s k (p ∘ cell i)) (b : Fits s k (p ∘ cell j)) (flat : s = 4-k) :
    p (.inr i) = p (.inr j) := by
  have ea : p (.inl 0) + p (.inl 1) = p (.inl 2) + p (.inr i) := a.flat_tip flat
  have eb : p (.inl 0) + p (.inl 1) = p (.inl 2) + p (.inr j) := b.flat_tip flat
  exact add_left_cancel (ea.symm.trans eb)

assert_kernel_only Fits.slack
assert_kernel_only Fits.flat_tip
assert_kernel_only flat_equal

end TetraStereo.Combinatorics.Universal.Flip.Fan
