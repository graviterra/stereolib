import TetraStereo.Gaussian.ScalarFrameRing
import TetraStereo.Gaussian.ScalarArithmeticRing

/-!
# Graviterra — one embedding fixing the marked shear and the whole center

A corrected change of basis followed by diagonal amplification takes the
first preserver ring onto the ring with independently named components.
On the full endomorphism ring the image is the commutant of broadcasts.
All central arithmetic parameters and the shear are kept simultaneously.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Reconstruction
open ArithmeticClosure (Match move)
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {D E : Old (V I u hu)} {g T : V I u hu ≃+ V I u hu}

local notation "R" => Module.End ℚ (V I u hu)
local notation "Zed" => Central (ambient (model I u hu))

structure Marked (d : Selection D) (s : Selection E) (Φ : R →+* R) : Prop where
  injective : Injective Φ
  image : (endRing d.experiment_sub.old).map Φ = endRing s.experiment_sub.old
  range : ∀ f, f ∈ Set.range Φ ↔ Uniform f
  shear : Φ (asLinear (Shear.shear I u hu)) = asLinear (Shear.shear I u hu)
  center : ∀ f : R, Zed f → Φ f = f

def extend (c : Chart (model I u hu) I) (g : V I u hu ≃+ V I u hu) :=
  (diagonal c).comp (move g).toRingHom

theorem extend_fixed (c : Chart (model I u hu) I) {f : R}
    (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph f))
    (h : Uniform f) (a : ∀ x, g (f x) = f (g x)) : extend c g f = f := by
  change diagonal c (move g f) = _
  rw [ArithmeticClosure.move_fixed f a,fixed c h hx]

theorem marked (d : Selection D) (s : Selection E)
    (a : ArithmeticClosure.send T D E) (b : ArithmeticClosure.send T.symm E D)
    (t : (ambient (model I u hu)).alg.has (ScalarTerms.graph T))
    (z : (ambient (model I u hu)).alg.has (ScalarTerms.graph T.symm))
    (sub : ScalarJoint.Contains E (shared u hu I))
    (up : ScalarJoint.Contains E (pulled E)) :
    ∃ g c, Match D T (Shear.shear I u hu) g ∧ Marked d (pull_selection s) (extend c g) := by
  obtain ⟨g,m⟩ := ArithmeticClosure.repair_selection d s a t z
  obtain ⟨c⟩ := charts (model I u hu) I inferInstance
  have H := ArithmeticClosure.image_eq d.experiment_sub.old s.experiment_sub.old
    (m.forwards d.experiment_sub.old a) (m.backwards d.experiment_sub.old b)
  refine ⟨g,c,m,(faithful c).comp (move g).injective,?_,?_,?_,?_⟩
  · rw [extend,← Subring.map_map,H,image c s sub up]
  · intro f
    rw [← range_iff c f]
    exact ⟨fun ⟨x,e⟩ => ⟨move g x,e⟩,fun ⟨x,e⟩ => ⟨(move g).symm x,by
      change diagonal c (move g ((move g).symm x)) = f
      rwa [RingEquiv.apply_symm_apply]⟩⟩
  · exact extend_fixed c d.admissible_shear.graph
      (uniform_of_preserves u hu full_view.admissible_shear.keep) m.mark
  intro f hf
  exact extend_fixed c hf.1 (fun i x => (hf.2 _ (Cycle.broadcast_graph u hu i) x).symm)
    (m.central t hf)

namespace Marked
variable {s : Selection D} {b : Selection E} {Φ : Module.End ℚ (V I u hu) →+* Module.End ℚ (V I u hu)} (p : Marked s b Φ)
include p

theorem iso : Nonempty (endRing s.experiment_sub.old ≃+* endRing b.experiment_sub.old) :=
  ⟨((endRing s.experiment_sub.old).equivMapOfInjective Φ p.injective).trans
    (RingEquiv.subringCongr p.image)⟩

theorem preserves (f : R) :
    EndPreserves E (Φ f) ↔ EndPreserves D f := by
  change Φ f ∈ endRing b.experiment_sub.old ↔ f ∈ endRing s.experiment_sub.old
  rw [← p.image,Subring.mem_map]
  exact ⟨fun ⟨x,h,e⟩ => p.injective e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem ordinary (a : Dyadic.Field2) :
    Φ (asLinear (action I u hu a)) = asLinear (action I u hu a) :=
  p.center _ (central_ordinary I u hu a)

end Marked

#print axioms extend_fixed
#print axioms marked
#print axioms Marked.iso
#print axioms Marked.preserves
#print axioms Marked.ordinary

end Graviterra.Gaussian.Fold
end
