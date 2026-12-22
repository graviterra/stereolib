import TetraStereo.Gaussian.ScalarFrameEnd

/-!
# Graviterra — the two preserver rings are isomorphic

The endomorphisms preserving all arities of the common tests, and those
preserving independent component tests with selectors, form isomorphic
rings. The isomorphism leaves the uniform arithmetic operators in place.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Reconstruction
variable {A I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} (c : Chart (model I u hu) I)
  [Module ℚ (V I u hu)] {D : Old (V I u hu)}

local notation "R" => Module.End ℚ (V I u hu)

theorem pull_uniform {f : R} (h : EndPreserves (pulled D) f) : Uniform f := by
  intro i x
  exact h (selector u hu D (fun _ => some i))
    (ScalarLift.pair x (Cycle.broadcast u hu i x)) rfl

variable (s : Selection D) (sub : ScalarJoint.Contains D (shared u hu I))
  (up : ScalarJoint.Contains D (pulled D))

include s sub up in
theorem image :
    (endRing s.experiment_sub.old).map (diagonal c) =
      endRing (pull_selection s).experiment_sub.old := by
  apply SetLike.ext
  intro f
  rw [Subring.mem_map]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact pass_up c s hg
  intro h
  obtain ⟨g,rfl⟩ := (range_iff c f).mpr (pull_uniform (D := D) h)
  exact ⟨g,pass_down c sub up h,rfl⟩

def iso (s : Selection D) (sub : ScalarJoint.Contains D (shared u hu I))
    (up : ScalarJoint.Contains D (pulled D)) :
    endRing s.experiment_sub.old ≃+* endRing (pull_selection s).experiment_sub.old :=
  ((endRing s.experiment_sub.old).equivMapOfInjective (diagonal c) (faithful c)).trans
    (RingEquiv.subringCongr (image c s sub up))

theorem iso_apply (f : endRing s.experiment_sub.old) :
    (iso c s sub up f).val = diagonal c f.val := rfl

theorem iso_fixed (f : endRing s.experiment_sub.old)
    (h : Uniform f.val) (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph f.val)) :
    (iso c s sub up f).val = f.val := fixed c h hx

def Family.isomorphism (F : Family A) :
    endRing (F.selected_together I u hu).experiment_sub.old ≃+*
      endRing (F.selected_many I u hu).experiment_sub.old :=
  iso c (F.selected_together I u hu) (F.below_shared I u hu) (F.contains I u hu)

def all_frames :
    endRing (shared_view (I := I) (u := u) (hu := hu)).arithmetic ≃+*
      endRing (experiment I u hu).old := by
  have h : ScalarJoint.Contains (shared u hu I) (pulled (shared u hu I)) :=
    fun {_} [_] {_} p => reduce u hu (below u hu p)
  have t := iso c shared_view.toSelection (fun {_} [_] {_} p => p) h
  exact t.trans (RingEquiv.subringCongr (by
    apply SetLike.ext
    intro f
    change EndPreserves (pulled (shared u hu I)) f ↔ EndPreserves (observed I u hu) f
    exact ⟨fun h {_} [_] {_} p => h (reduce u hu p),
      fun h {_} [_] {_} p => h ((observed_iff u hu).mpr p)⟩))

#print axioms image
#print axioms iso
#print axioms iso_fixed
#print axioms Family.isomorphism
#print axioms all_frames

end Graviterra.Gaussian.Fold
end
