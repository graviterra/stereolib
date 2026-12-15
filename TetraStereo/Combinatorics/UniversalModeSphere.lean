import TetraStereo.Combinatorics.UniversalModeGap

/-! # Excluding collinear triples without an extra test

Every row of an orbit table has the same sum. Along a nonconstant
segment the sum of squared distances to all vertices is strictly convex.
Thus no third vertex lies on that segment. This also excludes overlapping
incident edges for the spatial realization chosen by reduction.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [AddCommGroup I]

def clear (p : I → E) := ∀ c a b, c ≠ a → c ≠ b → apart p (c,c,a,b)

omit [InnerProductSpace ℝ E] in
theorem sphere {p : I → E} {d : I → ℝ} (h : Table d p) (i : I) :
    ∑ j, ‖p i-p j‖^2 = ∑ j, d j := by
  unfold Table at h
  simp only [h]
  exact Equiv.sum_comp (Equiv.subRight i) d

theorem clear_of_table {p : I → E} {d : I → ℝ} (h : Table d p) (inj : Function.Injective p) :
    clear p := by
  intro c a b hca hcb s t _ _ eq
  have f : p c = atTime (p a) (p b) t := by simpa [atTime] using eq
  have ne : a ≠ b := by
    rintro rfl
    exact hca (inj (by simpa [atTime] using f))
  have g := sphere h c
  rw [f] at g
  simp only [to_point,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    sphere h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at g
  have zero : (Fintype.card I : ℝ) * (t*(1-t)*‖p a - p b‖^2) = 0 := by linarith
  have nonzero := (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne))))
  have z := (mul_eq_zero.mp zero).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nonzero) with e|e
  · exact hca (inj (by simpa [atTime,e] using f))
  have e' : t = 1 := by linarith
  exact hcb (inj (by simpa [atTime,e'] using f))

omit [Fintype I] [AddCommGroup I] in
theorem NoNew.clear {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : I → E} {y : I → F} (h : NoNew p y) (ok : Mode.clear p) : Mode.clear y :=
  fun c a b ha hb => h.segments (ok c a b ha hb)

assert_kernel_only sphere
assert_kernel_only clear_of_table
assert_kernel_only NoNew.clear
end
end TetraStereo.Combinatorics.Universal.Mode
