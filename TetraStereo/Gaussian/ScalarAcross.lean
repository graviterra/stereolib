import TetraStereo.Gaussian.ScalarGaussianTests
import TetraStereo.Gaussian.ShearDyadicUniversal

/-!
# Graviterra — the same exceptional set over all central field actions

An arbitrary field acting through the arithmetic center may replace the
coefficient field. The ordinary targets and the tests for them stay fixed.
Neither the coefficient action, the choice of its extension, nor the
nonconstant function changes the answer.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {K : Type} [Field K] {f : K →+* AddMonoid.End (V I u hu)}
  {ρ : RatFunc K →+* AddMonoid.End (V I u hu)}
  (R : CentralExtension I u hu f ρ)
  (hf : ∀ a, Central (ambient (model I u hu)) (f a))
  {z : RatFunc K}

include R

theorem CentralExtension.preserves (a : RatFunc K) : Preserves (observed I u hu) (ρ a) := by
  intro J _ P hp
  have hP := (experiment I u hu).old hp
  by_cases ha : a = 0
  · intro v _
    rw [ha,_root_.map_zero]
    exact (ambient (model I u hu)).zero hP
  obtain ⟨Q,hq⟩ := hP
  subst P
  intro v hv
  exact (R.fixed Q (keep_shear u hu (codes I) hp) a ha).subset ⟨v,hv,rfl⟩

include hf

theorem CentralExtension.setup (hz : CubicFunction.Nonconstant z) :
    Setup (ambient (model I u hu)) (observed I u hu) (fun c => action I u hu c) Cubic.q
      (CubicFunction.orbit ρ z) := by
  refine OrbitTest.relative ρ R.family (experiment I u hu) (central_ordinary I u hu)
    ?_ ?_ R.preserves hz
  · intro a
    rw [R.constants]
    exact hf a
  intro i
  rw [R.generator]
  rfl

theorem CentralExtension.profile (hz : CubicFunction.Nonconstant z) :
    Agrees (ranked (model I u hu)) (observed I u hu) (shear I u hu) (ρ z) := by
  have h : Agrees (ranked (model I u hu)) (observed I u hu) (Cubic.orbit (shear I u hu) 0)
      (CubicFunction.orbit ρ z 0) := (experiment I u hu).agrees (R.setup hf hz)
  simp only [CubicFunction.orbit_zero,Cubic.orbit,pow_zero,pow_one] at h
  intro A B C _ _ _ P hp i o k
  exact h hp i o k

theorem CentralExtension.test (hz : CubicFunction.Nonconstant z) (c : Dyadic.Field2) :
    (∀ t, passes I u hu c t) ↔
      ∃ J, Motion (observed I u hu) (pairOp (ρ z) (action I u hu c)) J := by
  have sw := swap_iff (R.setup hf hz) (contains_observed I u hu).linear
    (comparison_old I u hu (contains_observed I u hu).linear) c
  rw [CubicFunction.orbit_zero] at sw
  rw [← sw,← test_iff]
  exact ⟨fun a => Agrees.trans (Agrees.symm (R.profile hf hz)) a,
    fun a => Agrees.trans (R.profile hf hz) a⟩

omit R hf in
theorem uniform_over_fields (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)] :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ (K : Type) [Field K]
      (f : K →+* AddMonoid.End (V I u hu)),
      (∀ a, Central (ambient (model I u hu)) (f a)) →
      (∃ ρ, CentralExtension I u hu f ρ) ∧
      ∀ ρ, CentralExtension I u hu f ρ → ∀ z, CubicFunction.Nonconstant z → ∀ c,
        (c ∉ bad ↔ ∃ J, Motion (observed I u hu) (pairOp (ρ z) (action I u hu c)) J) := by
  refine ⟨_,bad_countable I u hu,?_⟩
  intro K _ f hf
  refine ⟨over_every_central_field I u hu f hf,?_⟩
  intro ρ R z hz c
  exact not_not.trans ((test_iff I u hu c).trans (R.test hf hz c))

#print axioms CentralExtension.preserves
#print axioms CentralExtension.setup
#print axioms CentralExtension.profile
#print axioms CentralExtension.test
#print axioms uniform_over_fields

end Graviterra.Gaussian
end
