import TetraStereo.Gaussian.ScalarPhysicalExchange
import TetraStereo.Gaussian.ScalarFrameRaw
import TetraStereo.Gaussian.ScalarFrameNamed

/-!
# Graviterra — identifying the two pairs of preserver rings on 168 components

Adjoin broadcasts to exactly the weighted covariant inputs. One map of
the ambient rational endomorphism ring identifies both preserver rings
at once, for the raw cuts and for the completed tests. It fixes the
shear and the whole arithmetic center.
-/

noncomputable section
namespace Graviterra.Gaussian.Physical

open Function Set Hat Shear ScalarTerms ScalarTable Reconstruction Fold
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev raw := readings.coordinated u hu request

theorem all_inputs (i : G) : Surjective (fun a => request a i) := by
  rintro ⟨g,p⟩
  exact ⟨(i*g,p),by simp [request]⟩

variable [Module ℚ (V G u hu)]

abbrev initial := readings.prior G u hu

theorem augmented {D : Old (V G u hu)} (l : WithLinear D ℚ) :
    ScalarJoint.Contains (initial u hu) D ↔ (raw u hu).carries D ∧ Broadcasts D := by
  constructor
  · intro a
    exact ⟨by
      rintro _ ⟨x,rfl⟩
      exact a (readings.first G u hu (request x)),
      fun i => a (broadcasts (readings.together G u hu).finite i)⟩
  exact fun h => readings.generate_finite u hu (z := request) all_inputs h.1 h.2 l

theorem augmented_closed {D : Old (V G u hu)} (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient (model G u hu)) D) :
    ScalarJoint.Contains (separate u hu) D ↔ (raw u hu).carries D ∧ Broadcasts D := by
  constructor
  · intro a
    exact ⟨by
      rintro _ ⟨x,rfl⟩
      exact a (readings.different G u hu (request x)),
      fun i => a (readings.frames G u hu (fun _ => some i))⟩
  exact fun h => readings.generate_closed u hu (z := request) all_inputs h.1 h.2 l cl

theorem initial_inside : InAmbient (ambient (model G u hu)) (initial u hu) :=
  fun {_} [_] {_} hp => (sep u hu).experiment_sub.old (readings.prior_sub G u hu hp)

theorem rings :
    ∃ Φ, Marked (cov u hu) (sep u hu) Φ ∧
      (endRing (raw u hu).inc).map Φ = endRing (initial_inside u hu) := by
  obtain ⟨Φ,p,r⟩ := aligned.both u hu
  refine ⟨Φ,p,?_⟩
  apply SetLike.ext
  intro f
  rw [Subring.mem_map]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (r g).mpr (((raw u hu).preserves g).mpr hg)
  intro h
  have un : Uniform f :=
    pull_uniform (D := (readings.together G u hu).finite) h
  obtain ⟨g,rfl⟩ := (p.range f).mpr un
  exact ⟨g,((raw u hu).preserves g).mp ((r g).mp h),rfl⟩

omit [Module ℚ (V G u hu)] in
theorem simultaneous :
    letI := scalars G u hu
    ∃ Φ : Module.End ℚ (V G u hu) →+* Module.End ℚ (V G u hu),
      Marked (cov u hu) (sep u hu) Φ ∧
      (endRing (raw u hu).inc).map Φ = endRing (initial_inside u hu) ∧
      (∀ f, EndPreserves (separate u hu) (Φ f) ↔ EndPreserves (covariant u hu) f) ∧
      (∀ f, (separate u hu).has (ScalarTerms.graph (Φ f)) ↔
        (covariant u hu).has (ScalarTerms.graph f)) ∧
      ∀ c, Φ (asLinear (action G u hu c)) = asLinear (action G u hu c) := by
  letI := scalars G u hu
  obtain ⟨Φ,p,h⟩ := rings u hu
  exact ⟨Φ,p,h,p.preserves,p.graph,p.ordinary⟩

#print axioms all_inputs
#print axioms augmented
#print axioms augmented_closed
#print axioms rings
#print axioms simultaneous

end Graviterra.Gaussian.Physical
end
