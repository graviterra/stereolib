import TetraStereo.Combinatorics.UniversalMolClarSixRankEvent

/-! # A generic local probability cannot tie a fixed inequivalent pair
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame

variable {I H : Type*} [Fintype I] [Fintype H] {S : Finset ℂ}
  {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H} {x y : I → ℂ}
  {p q : Curve.Vector H} {z : Coord H → ℝ}

theorem universal (c : Complex.I ∈ S) (u : Defined S p) (v : Defined S q)
    (g : AlgebraicIndependent (rational S) (asComplex z))
    (e : event (raw z) p = event (raw z) q) :
    ∀ w, event w p = event w q := by
  have t : intensity c u = intensity c v := by
    apply g
    rw [intensity_eval,intensity_eval,e]
  intro w
  have b := congrArg (MvPolynomial.aeval (asComplex (encode w))) t
  rw [intensity_eval,intensity_eval,decode_raw] at b
  exact Complex.ofReal_injective b

theorem all_products (e : ∀ w, event w p = event w q) :
    ¬ Free (tensor H p) (tensor H q) := by
  have a := axis_equation (f := p) (g := q) (fun w _ => e w)
  have l : Curve.level (tensor H p) = Curve.level (tensor H q) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t,rfl⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [level_real,level_real,tensor_eval,tensor_eval]
    exact congrArg Complex.ofReal (e _)
  obtain ⟨c,_,h⟩ := proportional a l
  intro f
  exact one_ne_zero (f.relation (a := 1) (b := c) (by simpa using h)).1

theorem defined_linear (a : RealBasis F) (u : constants F ⊆ S)
    (h : ∀ i, x i ∈ S) (k : ∀ i, flip x i ∈ S) :
    Defined S (F x) := by
  intro j
  refine ⟨code_algebra u h j,?_⟩
  change flip (F x) j ∈ _
  rw [←code_flip a]
  exact code_algebra u k j

theorem signals_defined (a : RealBasis F) (u : constants F ⊆ S) (x y : I → ℂ) :
    Defined (S ∪ entries (signals x y)) (F x) ∧ Defined (S ∪ entries (signals x y)) (F y) :=
  ⟨defined_linear a (u.trans subset_union_left)
    (fun i => mem_union_right _ (entry (signals x y) (0,i)))
    (fun i => mem_union_right _ (entry (signals x y) (3,i))),
    defined_linear a (u.trans subset_union_left)
      (fun i => mem_union_right _ (entry (signals x y) (1,i)))
      (fun i => mem_union_right _ (entry (signals x y) (2,i)))⟩

assert_kernel_only universal
assert_kernel_only all_products
assert_kernel_only signals_defined
end
end TetraStereo.Clar.Six.Rank
