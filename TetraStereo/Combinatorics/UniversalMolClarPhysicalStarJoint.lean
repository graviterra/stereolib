import TetraStereo.Combinatorics.UniversalMolClarPhysicalStar

/-! # One joint outcome on the optimal star repairs a single loss

Any of the sixteen X/X/Z/Z results can be retained. The signed
calibration is exact at the probability level, with no conditioning
on the spectator labels or an unknown denominator.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {i j : I} {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def starEvent (R S : Drawing E) (i j : I) (z : Bits I) :=
  marginal (footprint R S i j) (edgeAxes i j) z

theorem collision.star_distance (f : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j) :
    variation (ray P Q R S) (ray R S P Q) (edgeAxes i j) = Star.overlap P.val Q.val := by
  apply f.variation_eq (edge_flips ..)
  intro p
  have u := sub_eq_zero.mpr (variation_zero.mp p (edgeBits i j false true))
  change reference (vector (state P Q R S)) (vector (state R S P Q)) i j = 0 at u
  rw [calibrate_edge f m n] at u
  simp at u

theorem collision.star_ratio (f : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j) :
    Physical.contrast (ray P Q R S) (ray R S P Q) (matrix (spokes R S i j)) =
      (-8 * (Star.count P.val Q.val : ℂ)) * reference (ray P Q R S) (ray R S P Q) i j := by
  rw [f.star m n,Star.overlap_count,ray,ray,calibrate_edge f m n,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,pow_add]
  ring_nf

theorem star_moment (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q i j) (n : ¬used R S i j)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (same : SameZ A B) :
    contrast A B (matrix (spokes R S i j)) =
      (-8 * (Star.count P.val Q.val : ℂ)) * reference A B i j := by
  have f : collision P Q R S := loss.same
  obtain ⟨c,p⟩ := ratio loss ha ma hb mb same
  rw [p _ (refines_pauli (spoke_letter _ _ _ _)),f.star_ratio m n,
    reference,reference,p (edgeTest i j false true) (refines_joint _ _),mul_left_comm]

theorem star_outcome (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q i j) (n : ¬used R S i j)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (same : SameZ A B) (z : Bits I) :
    contrast A B (starEvent R S i j z) =
      signs (footprint R S i j) z (footprint R S i j) * (-(Star.count P.val Q.val : ℂ)/2) *
        reference A B i j := by
  have f : collision P Q R S := loss.same
  have k := f.star_size m n
  have e := top_moment ha hb same k.le (edgeAxes i j) z
  rw [k,spoke_mask,star_moment loss m n ha ma hb mb same] at e
  rw [starEvent]
  linear_combination e/16

theorem star_repair (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q i j) (n : ¬used R S i j)
    (z : Bits I) : Supplement E (fun _ : Unit => starEvent R S i j z) := by
  have f : collision P Q R S := loss.same
  rw [repair_iff loss (L := fun _ : Unit => starEvent R S i j z) (fun _ => refines_marginal _ _ _)]
  refine ⟨(),?_⟩
  intro e
  have h : ‖contrast (ray P Q R S) (ray R S P Q) (starEvent R S i j z)‖ = 0 := by rw [e,norm_zero]
  rw [starEvent,four_norm (A := ray P Q R S) (B := ray R S P Q) (drawn_state ..)
    (drawn_state ..) f.same (f.star_size m n),spoke_mask,f.star m n,norm_mul,norm_neg,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Star.overlap_pos _ _)] at h
  have pos := Star.overlap_pos P.val Q.val
  exact (by positivity : (2:ℝ) * Star.overlap P.val Q.val / 16 ≠ 0) h

assert_kernel_only collision.star_distance
assert_kernel_only collision.star_ratio
assert_kernel_only star_moment
assert_kernel_only star_outcome
assert_kernel_only star_repair
end
end TetraStereo.Clar.Physical
