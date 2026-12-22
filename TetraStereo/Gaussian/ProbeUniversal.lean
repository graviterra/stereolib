import TetraStereo.Gaussian.ProbeObserved
import TetraStereo.Gaussian.ShearDyadicUniversal

/-!
# Graviterra — the same probe for every central coefficient field

Fix any central field action on the Gaussian arithmetic space. There
is a rational-function extension with the original shear as variable.
Every nonzero element of that extension fixes all the old observations,
whereas the previously constructed sensor distinguishes its projective
classes. The assertion is internal to each field action.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Gaussian

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {K : Type} [Field K]

theorem universal (f : K →+* AddMonoid.End (V I u hu))
    (hf : ∀ a, ScalarTable.Central (ambient (model I u hu)) (f a)) :
    ∃ ρ, CentralExtension I u hu f ρ ∧ Code ρ (sensor I u hu) ∧
      Invisible (observed I u hu) ρ ∧ Beyond (observed I u hu) ρ (sensor I u hu) := by
  obtain ⟨ρ,h⟩ := over_every_central_field I u hu f hf
  have co := central_code I u hu ρ h.generator
    (fun a => by rw [h.constants]; exact hf a) h.family.has
  have inv : Invisible (observed I u hu) ρ := by
    intro J _ P hp
    obtain ⟨Q,rfl⟩ := (show Named P from (experiment I u hu).old hp)
    exact h.fixed Q (keep_shear u hu (codes I) hp)
  exact ⟨ρ,h,co,inv,co.beyond inv (experiment I u hu).old⟩

#print axioms universal

end Graviterra.Probe
