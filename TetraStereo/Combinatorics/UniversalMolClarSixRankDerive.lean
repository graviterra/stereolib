import TetraStereo.Combinatorics.UniversalMolClarSixRankSimple

/-! # Unique finite derivations agree on overlaps in algebraic extensions
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open IntermediateField AdjoinSimple

variable (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
  [CharZero K] [Differential K] [Algebra.IsAlgebraic K E]

def differentialValue (x : E) : E :=
  letI : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  (Differential.deriv (gen K x) : K⟮x⟯)

theorem overlap (A : IntermediateField K E) [FiniteDimensional K A] (x : A) :
    differentialValue K (x : E) = (Differential.deriv x : A) := by
  letI : FiniteDimensional K K⟮(x:E)⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have h : K⟮(x:E)⟯ ≤ A := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.property)
  let f := inclusion h
  exact congrArg (fun y : A => (y : E)) (Differential.algHom_deriv' f f.injective (gen K (x:E)))

theorem coefficient (x : K) :
    differentialValue K (algebraMap K E x) = algebraMap K E (Differential.deriv x) := by
  let A := (⊥ : IntermediateField K E)
  have h := overlap K A (algebraMap K A x)
  rw [deriv_algebraMap] at h
  exact h

theorem operations (x y : E) :
    differentialValue K (x+y) = differentialValue K x + differentialValue K y ∧
    differentialValue K (x*y) = x*differentialValue K y + y*differentialValue K x := by
  let A := IntermediateField.adjoin K ({x,y} : Set E)
  letI : FiniteDimensional K A := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral _) (Algebra.IsIntegral.isIntegral _)
  let a : A := ⟨x,subset_adjoin K _ (by simp)⟩
  let b : A := ⟨y,subset_adjoin K _ (by simp)⟩
  have s := overlap K A (a+b)
  have m := overlap K A (a*b)
  rw [map_add] at s
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at m
  rw [show differentialValue K x = _ from overlap K A a,
    show differentialValue K y = _ from overlap K A b]
  exact ⟨s,m⟩

theorem extend :
    ∃ D : Differential E, ∀ a : K, D.deriv (algebraMap K E a) = algebraMap K E (Differential.deriv a) := by
  have z : differentialValue K (0:E) = 0 := by simpa using (coefficient (E := E) K 0)
  have o : differentialValue K (1:E) = 0 := by simpa using (coefficient (E := E) K 1)
  let f : E →+ E := {
    toFun := differentialValue K
    map_zero' := z
    map_add' := fun m n => (operations K m n).1 }
  exact ⟨⟨⟨f.toIntLinearMap,o,fun m n => (operations K m n).2⟩⟩,coefficient K⟩

assert_kernel_only overlap
assert_kernel_only extend
end
end TetraStereo.Clar.Six.Rank
