import TetraStereo.Combinatorics.UniversalMolClarSixDoubleRadius

/-! # Substituting small and large ordinary points for the two tangents
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {n : ℕ} {S : Finset ℂ} {l h : Bool} {x y : ℂ}

theorem Rule.left_lower (a : Rule n true false S) : RealSection (n-1) S := by
  have e : Pencil n S := fun P Q p q r t f m =>
    a P Q p q r t f (fun _ => m) (by simp)
  intro P Q p q r t f
  have i := f.positive p q
  exact e.lower (by omega) P Q p q r t f

theorem Rule.right_lower (a : Rule n false true S) : RealSection (n-1) S := by
  intro P Q p q r t f
  have i := f.positive p q
  refine a P Q (by omega) (by omega) r t f (by simp) ?_
  intro _
  rw [minor,coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n by omega),zero_mul,zero_mul,sub_zero]

theorem Safe.left (a : Safe n true h S x 0) (u : 0 < x.im) :
    Rule n false h (insert x S) := by
  intro P Q p q r t f _ e s
  exact a.test p q r t f (fun _ => Or.inr ⟨u,s _ (mem_insert_self _ _)⟩)
    (fun m => Or.inl ⟨rfl,e m⟩) fun _ j => s _ (mem_insert_of_mem j)

theorem Safe.right (a : Safe n l true S 0 y⁻¹) (u : 0 < y.im) :
    Rule n l false (insert y S) := by
  intro P Q p q r t f e _ s
  exact a.test p q r t f (fun m => Or.inl ⟨rfl,e m⟩)
    (fun _ => Or.inr ⟨y,rfl,u,s _ (mem_insert_self _ _)⟩) fun _ j => s _ (mem_insert_of_mem j)

theorem Safe.both (a : Safe n true true S x y⁻¹) (u : 0 < x.im) (v : 0 < y.im) :
    RealSection n (insert x (insert y S)) := by
  intro P Q p q r t f s
  refine a.test p q r t f (fun _ => Or.inr ⟨u,s _ (mem_insert_self _ _)⟩)
    (fun _ => Or.inr ⟨y,rfl,v,s _ (mem_insert_of_mem (mem_insert_self _ _))⟩) ?_
  exact fun _ j => s _ (mem_insert_of_mem (mem_insert_of_mem j))

assert_kernel_only Rule.left_lower
assert_kernel_only Rule.right_lower
assert_kernel_only Safe.both
end
end TetraStereo.Clar.Six.Double
