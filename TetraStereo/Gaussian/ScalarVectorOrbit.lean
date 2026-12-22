import TetraStereo.Gaussian.ScalarOrbitCriterion

/-!
# Graviterra — an exact criterion on the original Gaussian vectors

For an ordinary target, plain similarity over the observed predicates
already decides whether full joint rank exchange exists. Even the
one-way map in the direction from the ordinary scalar to the shear
suffices. No rank premise on that map occurs in the statement.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarJoint ScalarChain
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem orbit_iff_good (c : Dyadic.Field2) :
    SameOldOrbit (observed I u hu) (shear I u hu) (action I u hu c) ↔ good I u hu c := by
  have H := contains_observed I u hu
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    ScalarChain.orbit_iff (experiment I u hu) H.linear H.rankClosed
      (comparison_old I u hu H.linear) c

theorem embedding_iff_good (c : Dyadic.Field2) :
    Embeds (observed I u hu) (action I u hu c) (shear I u hu) ↔ good I u hu c := by
  have H := contains_observed I u hu
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    ScalarChain.embedding_iff (experiment I u hu) H.linear H.rankClosed
      (comparison_old I u hu H.linear) c

theorem avoids_iff_good (c : Dyadic.Field2) :
    Avoids (observed I u hu) (action I u hu c) ↔ good I u hu c := by
  have H := contains_observed I u hu
  simpa only [good,Cubic.orbit,pow_zero,pow_one] using
    ScalarChain.avoids_iff (experiment I u hu) H.linear H.rankClosed
      (comparison_old I u hu H.linear) c

theorem functions_orbit_iff {z : RatFunc Dyadic.Field2} (hz : CubicFunction.Nonconstant z)
    (c : Dyadic.Field2) : SameOldOrbit (observed I u hu)
      (shearFunctions I u hu z) (action I u hu c) ↔ good I u hu c := by
  have h := shearFunctions_like_shear I u hu hz
  rw [← orbit_iff_good]
  exact ⟨fun e => h.trans e,fun e => h.symm.trans e⟩

namespace Seven
section
variable [Module ℚ (W u hu)]

theorem solution_orbit {c : Dyadic.Field2} {j : W u hu ≃ₗ[ℚ] W u hu}
    (h : Solution u hu c j) : SameOldOrbit (observed Γ u hu) (U u hu) (M u hu c) := by
  refine ⟨j,h.forward,?_⟩
  intro K _ P hp v
  have e := (h.roles.same hp).2.1
  constructor
  · exact fun hv => e.subset ⟨v,hv,rfl⟩
  intro hm
  obtain ⟨w,hw,eq⟩ := e.symm.subset hm
  have : w = v := funext fun i => j.injective (congrFun eq i)
  exact this ▸ hw

theorem solution_iff (c : Dyadic.Field2) :
    (∃ j, Solution u hu c j) ↔ good Γ u hu c := by
  constructor
  · rintro ⟨j,hj⟩
    exact (orbit_iff_good Γ u hu c).mp (solution_orbit u hu hj)
  intro h
  obtain ⟨j,hj⟩ := (good_iff Γ u hu c).mp h
  exact ⟨j,solution u hu hj⟩

end

theorem exact_vectors :
    letI := scalars Γ u hu
    {c | ¬ SameOldOrbit (observed Γ u hu) (U u hu) (M u hu c)}.Countable ∧
    ∀ c, let D := observed Γ u hu
      let A := M u hu c
      let H := U u hu
      (SameOldOrbit D H A ↔ good Γ u hu c) ∧
      (Embeds D A H ↔ good Γ u hu c) ∧
      (Avoids D A ↔ good Γ u hu c) ∧
      ((∀ t, passes Γ u hu c t) ↔ good Γ u hu c) ∧
      ((∃ j, Solution u hu c j) ↔ good Γ u hu c) ∧
      ((∃ j, Symmetry u hu c j) ↔ good Γ u hu c) := by
  letI := scalars Γ u hu
  refine ⟨(bad_countable Γ u hu).mono ?_,fun c =>
    ⟨orbit_iff_good Γ u hu c,embedding_iff_good Γ u hu c,avoids_iff_good Γ u hu c,
      (test_iff Γ u hu c).symm,solution_iff u hu c,(good_iff Γ u hu c).symm⟩⟩
  exact fun c h g => h ((orbit_iff_good Γ u hu c).mpr g)

#print axioms orbit_iff_good
#print axioms embedding_iff_good
#print axioms avoids_iff_good
#print axioms functions_orbit_iff
#print axioms solution_orbit
#print axioms solution_iff
#print axioms exact_vectors

end Seven
end Graviterra.Gaussian
end
