import TetraStereo.Gaussian.ScalarSingleCanonical
import TetraStereo.Gaussian.ShearDyadicHomogeneity

/-!
# Graviterra — matching score profiles give actual old-preserving similarity

This implication holds for every pair of arithmetic endomorphisms.
The same map realizes the canonical isometry of completed diagrams.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Hat Gaussian ScalarTerms ScalarTable

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S}

theorem same_old_orbit (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y))
    (a : Agrees (ranked S) D X Y) : Gaussian.SameOldOrbit D X Y := by
  have h : Match (ambient S) D X Y := ⟨hd,hx,hy,a⟩
  obtain ⟨g,hg,impl⟩ := exists_motion hd l hx hy a
  exact ⟨g,hg.maps,fun {_} [_] {_} hp => impl.fixed h hp⟩

#print axioms same_old_orbit

end Graviterra.ScalarSingle
end
