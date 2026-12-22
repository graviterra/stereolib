import TetraStereo.Gaussian.ShearBasis
import TetraStereo.Gaussian.ShearWeights

/-!
# Graviterra — weighted cuts and their finite transport error

Choose arbitrary invertible change-of-basis data and a score on the eight
exterior monomials. Membership in the cut asks that all coordinates below a
threshold vanish. Under a transport congruent to the identity modulo two,
the possible failure of membership is determined by the finite boundary
strip alone.
-/

noncomputable section
namespace Graviterra.Shear

variable {N m : ℕ}

/-- A basis matrix and its inverse, repeated on every tensor slot. -/
structure Frame (N : ℕ) where
  basis : Mat N
  dual : Mat N
  right : basis * dual = 1
  left : dual * basis = 1

/-- Each frame can be independently adapted to the requested reading. -/
structure Adapted (N m : ℕ) extends Frame N where
  score : Score
  threshold : ℝ

namespace Frame

def coords (F : Frame N) (m : ℕ) : Stage N m →+ Coords N m :=
  (run m F.dual).comp (read N m)

theorem coords_bijective (F : Frame N) (m : ℕ) : Function.Bijective (F.coords m) := by
  have h : Function.Bijective (run m F.dual) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨run m F.basis, fun x => by rw [run_mul, F.right, run_one],
        fun x => by rw [run_mul, F.left, run_one]⟩
  exact h.comp (read_bijective N m)

/-- Conjugating a 1+2D transport through an arbitrary adapted basis retains
the factor of two. -/
theorem transport (F : Frame N) (m : ℕ) (c d : ℤ) (x : Stage N m) :
    F.coords m (T N (1+2*c) (2*d) m x) =
      run m (close (F.dual * increment N c d * F.basis)) (F.coords m x) := by
  change run m F.dual (read N m _) =
    run m (close (F.dual * increment N c d * F.basis)) (run m F.dual (read N m x))
  rw [read_T, run_mul, run_mul]
  have h (D : Mat N) : F.dual * close D = close (F.dual * D * F.basis) * F.dual := by
    unfold close
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_assoc (F.dual * D), F.right, mul_one]
  rw [h]

end Frame

namespace Adapted
variable (F : Adapted N m)

/-- Upper score cut in the original additive group. -/
def upper : AddSubgroup (Stage N m) where
  carrier := {x | ∀ w, F.score.value w < F.threshold → F.coords m x w = 0}
  zero_mem' := by intro w _; simp
  add_mem' := by
    intro x y hx hy w hw
    rw [map_add, Pi.add_apply, hx w hw, hy w hw, zero_add]
  neg_mem' := by
    intro x hx w hw
    rw [map_neg, Pi.neg_apply, hx w hw, neg_zero]

abbrev Band := F.score.Band m N F.threshold
abbrev Record := F.Band → R N

/-- Projection onto the potentially troublesome entries. -/
def record (x : Stage N m) : F.Record := fun w => F.coords m x w.val

lemma safe_input {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) {w : Word m}
    (hw : F.score.value w < F.threshold + (3*N : ℕ) * F.score.gap) :
    F.coords m (x-y) w = 0 := by
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  by_cases h : F.score.value w < F.threshold
  · exact (hx w h).trans (hy w h).symm
  exact congrFun e ⟨w, le_of_not_gt h, hw⟩

/-- Words outside the strip either have zero input or cannot contribute
to an output below the threshold. -/
theorem transported_sub (c d : ℤ) {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) :
    T N (1+2*c) (2*d) m (x-y) ∈ F.upper := by
  intro w hw
  rw [Frame.transport, run_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : N ≤ (changed w v).card
  · rw [tp_far _ h, zero_mul]
  have hv := F.score.value_le w v (le_of_not_ge h)
  rw [F.safe_input hx hy e (hv.trans_lt (add_lt_add_left hw _)), mul_zero]

theorem shear_sub {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) : U N m (x-y) ∈ F.upper := by
  simpa only [mul_zero, add_zero, mul_one, T_U] using F.transported_sub 0 1 hx hy e

theorem cube_sub {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) : L N m (x-y) ∈ F.upper := by
  simpa only [show (1:ℤ)+2*1 = 3 by rfl, mul_zero, L] using F.transported_sub 1 0 hx hy e

end Adapted

#print axioms Frame.coords_bijective
#print axioms Frame.transport
#print axioms Adapted.transported_sub
#print axioms Adapted.shear_sub
#print axioms Adapted.cube_sub

end Graviterra.Shear
end
