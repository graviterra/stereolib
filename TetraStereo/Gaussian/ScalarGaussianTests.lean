import TetraStereo.Gaussian.ScalarUniform
import TetraStereo.Gaussian.ScalarSamples

/-!
# Graviterra — an exact countable family of inequalities for the ordinary scalars

Use only finite formulas in the original countable catalogue, with
rational operations and partial frame selectors. Each inequality compares
a unary response of the proposed scalar to finitely many responses of
integer multipliers. The entries are ranks in the limiting geometry.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def testsBase := ScalarGenerated.fragment (sensors u hu (codes I))

def testsAt (n : ℕ) :=
  {P : Set (Sorts Unit n → V I u hu) // (testsBase I u hu).has P}

instance countable_tests (n : ℕ) : Countable (testsAt I u hu n) :=
  (ScalarSyntax.finite_countable (ScalarGenerated.expanded (sensors u hu (codes I))) _).to_subtype

abbrev Test := (Σ n, testsAt I u hu n) × Bool × Finset ℕ

theorem tests_countable : Countable (Test I u hu) := by infer_instance

def passes (c : Dyadic.Field2) (t : Test I u hu) : Prop :=
  let P := t.1.2.val
  let r := sample (ranked (model I u hu)) P t.2.1
  (∑ j ∈ t.2.2, |r (j : AddMonoid.End (V I u hu)) - r (action I u hu c)|) ≤
    (ranked (model I u hu)).G.d (select enter '' P)

theorem tests_in : ScalarJoint.Contains (testsBase I u hu) (observed I u hu) :=
  fun {_} [_] {_} hp => ScalarClosed.into (ranks _) (ScalarGenerated.inside
    (data u hu (codes I))) hp

theorem pass_iff (c : Dyadic.Field2) :
    (∀ t, passes I u hu c t) ↔ Fits (ranked (model I u hu)) (testsBase I u hu)
      ((fun a => action I u hu a) ∘ Cubic.q) (action I u hu c) := by
  have he : ((fun a => (action I u hu a : V I u hu →+ V I u hu)) ∘ Cubic.q) =
      (fun j => ((j : ℕ) : AddMonoid.End (V I u hu))) := funext (comparison I u hu)
  rw [he]
  constructor
  · intro h n P hp b s
    exact h (⟨n,⟨P,hp⟩⟩,b,s)
  intro f t
  exact f t.1.2.property t.2.1 t.2.2

theorem test_iff (c : Dyadic.Field2) :
    good I u hu c ↔ ∀ t, passes I u hu c t := by
  rw [pass_iff]
  have eq : Cubic.orbit (shear I u hu) 0 = shear I u hu := by simp [Cubic.orbit]
  unfold good
  rw [← eq]
  constructor
  · exact fun a => fits_of_agrees (experiment I u hu) (tests_in I u hu) a
  intro f
  have li := (contains_observed I u hu).linear
  apply (ScalarJoint.same_iff (experiment I u hu) li (comparison_old I u hu li) c).mp
  apply dense_swap (experiment I u hu) (tests_in I u hu) (fun h => h.2)
  exact fits_swap (experiment I u hu) (tests_in I u hu)
    (comparison_old I u hu (ScalarGenerated.laws (sensors u hu (codes I)))) f

theorem finite_obstruction (c : Dyadic.Field2) :
    (¬ ∃ J, Motion (observed I u hu) (pairOp (shear I u hu) (action I u hu c)) J) ↔
      ∃ t, ¬ passes I u hu c t := by
  rw [← good_iff,test_iff,not_forall]

theorem test_functions {z : RatFunc Dyadic.Field2} (hz : CubicFunction.Nonconstant z)
    (c : Dyadic.Field2) :
    (∀ t, passes I u hu c t) ↔ ∃ J, Motion (observed I u hu)
      (pairOp (shearFunctions I u hu z) (action I u hu c)) J :=
  (test_iff I u hu c).symm.trans (functions_iff I u hu hz c)

#print axioms tests_countable
#print axioms tests_in
#print axioms pass_iff
#print axioms test_iff
#print axioms finite_obstruction
#print axioms test_functions

end Graviterra.Gaussian
end
