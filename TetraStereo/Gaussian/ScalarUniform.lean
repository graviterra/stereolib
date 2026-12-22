import TetraStereo.Gaussian.ScalarJointCriterion
import TetraStereo.Gaussian.ShearDyadicExchange

/-!
# Graviterra — a single exceptional set works for the entire rational function field

The set is exact for exchanges preserving all joint ranks. For a given
ordinary scalar, either every nonconstant rational function of the shear
can be exchanged with it, or none can. The involution may depend on the
function as well as the scalar. No union of uncountably many null sets is used.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

omit [Module ℚ (V I u hu)] in
theorem comparison (j : ℕ) : action I u hu (Cubic.q j) =
    (j : AddMonoid.End (V I u hu)) := Cubic.q_scalar _ _

theorem comparison_old {D : Old (V I u hu)} (l : WithLinear D ℚ) (j : ℕ) :
    D.has (ScalarTerms.graph (action I u hu (Cubic.q j))) := by
  rw [comparison]
  have e : (fun x : V I u hu => (j : ℚ) • x) = ⇑(j : AddMonoid.End (V I u hu)) := by
    funext x
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  have h := l.scalar (j : ℚ)
  rwa [e] at h

def good (c : Dyadic.Field2) : Prop :=
  Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu) (action I u hu c)

theorem bad_countable : {c | ¬ good I u hu c}.Countable := by
  have h := ScalarJoint.small (experiment I u hu) (contains_observed I u hu).linear
    (comparison_old I u hu (contains_observed I u hu).linear)
    (ScalarGenerated.dense (data u hu (codes I)))
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using h

theorem good_iff (c : Dyadic.Field2) : good I u hu c ↔
    ∃ J, Motion (observed I u hu) (pairOp (shear I u hu) (action I u hu c)) J := by
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    swap_iff (experiment I u hu) (contains_observed I u hu).linear
      (comparison_old I u hu (contains_observed I u hu).linear) c

variable {z : RatFunc Dyadic.Field2}

theorem functions_agree (hz : CubicFunction.Nonconstant z) :
    Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu)
      (shearFunctions I u hu z) := by
  have a : Agrees (ranked (model I u hu)) (observed I u hu) (Cubic.orbit (shear I u hu) 0)
      (CubicFunction.orbit (shearFunctions I u hu) z 0) :=
    (experiment I u hu).agrees (shearFunctions_experiment I u hu hz)
  simp only [CubicFunction.orbit_zero,Cubic.orbit,pow_zero,pow_one] at a
  intro A B C _ _ _ P hp i o k
  exact a hp i o k

theorem functions_iff (hz : CubicFunction.Nonconstant z) (c : Dyadic.Field2) :
    good I u hu c ↔ ∃ J, Motion (observed I u hu)
      (pairOp (shearFunctions I u hu z) (action I u hu c)) J := by
  have sw := swap_iff (shearFunctions_experiment I u hu hz)
    (contains_observed I u hu).linear
    (comparison_old I u hu (contains_observed I u hu).linear) c
  rw [CubicFunction.orbit_zero] at sw
  rw [← sw]
  have a : Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu)
      (shearFunctions I u hu z) := functions_agree I u hu hz
  exact ⟨fun h => Agrees.trans (Agrees.symm a) h,fun h => Agrees.trans a h⟩

theorem uniform : ∃ bad : Set Dyadic.Field2, bad.Countable ∧
    ∀ (z : RatFunc Dyadic.Field2), CubicFunction.Nonconstant z → ∀ c,
      (c ∉ bad ↔ ∃ J, Motion (observed I u hu)
        (pairOp (shearFunctions I u hu z) (action I u hu c)) J) := by
  refine ⟨_,bad_countable I u hu,?_⟩
  intro z hz c
  exact not_not.trans (functions_iff I u hu hz c)

theorem functions_scores (hz : CubicFunction.Nonconstant z)
    {L J K : Type} [Fintype L] [Fintype J] [Fintype K] {P : Set (L → V I u hu)}
    (hp : (observed I u hu).has P) (i o : J → L) (k : K → L)
    (s : Finset Dyadic.Field2) :
    (∑ c ∈ s, |score (ranked (model I u hu)) P i o k (action I u hu c) -
      score (ranked (model I u hu)) P i o k (shearFunctions I u hu z)|) ≤
      (ranked (model I u hu)).G.d (select i '' P) := by
  have h := (shearFunctions_experiment I u hu hz).errors i o k hp s
  rw [CubicFunction.orbit_zero] at h
  exact h

#print axioms comparison_old
#print axioms bad_countable
#print axioms good_iff
#print axioms functions_agree
#print axioms functions_iff
#print axioms uniform
#print axioms functions_scores

end Graviterra.Gaussian
end
