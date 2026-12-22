import TetraStereo.Gaussian.ShearDyadicUniversal

/-!
# Graviterra — exact criteria inside every central field extension

All nonconstant rational functions belong to one observable orbit, even
across coefficient fields. The observed members of each extension are
precisely the constants whose original coefficient graphs were observed.
Centrality in the arithmetic table singles out all the constants.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {K : Type} [Field K]

theorem shear_operator_polynomial {d : ℕ} (A : Fin (d+1) → AddMonoid.End (V I u hu))
    (coeff : ∀ i, (observed I u hu).has (ScalarTerms.graph (A i)) ∨
      Central (ambient (model I u hu)) (A i))
    (top : Injective (A (Fin.last d))) :
    Bijective (∑ i, A i * (shear I u hu) ^ i.val : AddMonoid.End (V I u hu)) := by
  have M := experiment I u hu
  have inv := OrbitTest.invertible A M (fun i => OrbitTest.admissible M.old (coeff i)) top
  simpa only [Cubic.orbit,pow_zero,pow_one] using inv

#print axioms shear_operator_polynomial

variable {I u hu} {f : K →+* AddMonoid.End (V I u hu)}
  {ρ : RatFunc K →+* AddMonoid.End (V I u hu)} (R : CentralExtension I u hu f ρ)
  {z : RatFunc K}

include R in
theorem CentralExtension.same_orbit (hz : CubicFunction.Nonconstant z) :
    SameOldOrbit (observed I u hu) (shear I u hu) (ρ z) := by
  obtain ⟨A,ha,sa⟩ := witnesses u hu (codes I)
  obtain ⟨B,hb,sb⟩ := R.exchange z hz
  obtain ⟨c,hc⟩ := Dyadic.outside (ha.union hb)
  obtain ⟨j,hj⟩ := sa c (fun e => hc (.inl e))
  obtain ⟨k,hk⟩ := sb c (fun e => hc (.inr e))
  exact hj.toInterchange.orbit.trans hk.orbit.symm

include R in
theorem CentralExtension.constant_of_visible
    (h : (observed I u hu).has (ScalarTerms.graph (ρ z)) ∨
      Central (ambient (model I u hu)) (ρ z)) : ∃ a, z = RatFunc.C a := by
  by_contra ne
  have d := (R.gap z (fun a e => ne ⟨a,e⟩) _ h).distance
  rw [ScalarTable.dist_self] at d
  norm_num at d

include R in
theorem CentralExtension.old_iff :
    (observed I u hu).has (ScalarTerms.graph (ρ z)) ↔
      ∃ a, z = RatFunc.C a ∧ (observed I u hu).has (ScalarTerms.graph (f a)) := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := R.constant_of_visible (.inl h)
    rw [e,R.constants] at h
    exact ⟨a,e,h⟩
  rintro ⟨a,rfl,h⟩
  rw [R.constants]
  exact h

include R in
theorem CentralExtension.central_iff (hf : ∀ a, Central (ambient (model I u hu)) (f a)) :
    Central (ambient (model I u hu)) (ρ z) ↔ ∃ a, z = RatFunc.C a := by
  refine ⟨fun h => R.constant_of_visible (.inr h),?_⟩
  rintro ⟨a,rfl⟩
  rw [R.constants]
  exact hf a

#print axioms CentralExtension.same_orbit
#print axioms CentralExtension.constant_of_visible
#print axioms CentralExtension.old_iff
#print axioms CentralExtension.central_iff

end Graviterra.Gaussian
end
