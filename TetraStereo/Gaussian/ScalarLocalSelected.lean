import TetraStereo.Gaussian.ScalarLocalApplied

/-!
# Graviterra — the local field test for every selected family of cuts

The same arithmetic action and the same shear work for each subdiagram.
Adding observations enlarges both the global field and the exceptional
locus. The tests and maps refer to the actual completed subdiagram.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarLocal ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {D : Old (V I u hu)}

structure Selection (D : Old (V I u hu)) : Prop where
  sub : ScalarJoint.Contains D (observed I u hu)
  linear : WithLinear D ℚ
  closed : ScalarGenerated.Closed (ambient (model I u hu)) D

variable (I u hu) in
theorem bare_selection : Selection (bare I u hu) :=
  ⟨fun {_} [_] {_} => bare_observed u hu,
    (contains_bare I u hu).linear,(contains_bare I u hu).rankClosed⟩

variable (u hu) in
theorem choose_tests {A : Type} (B : A → Frames I) (p : A → Tests I) :
    Selection (selected u hu B p).completed :=
  ⟨fun {_} [_] {_} hp => bare_observed u hu (selected_le u hu B p hp),
    (selected u hu B p).linear,(selected u hu B p).closed⟩

def excluded (D : Old (V I u hu)) :=
  {a | ¬ SameOldOrbit D (shear I u hu) (action I u hu a)}

theorem excluded_mono {A : Old (V I u hu)} (h : ScalarJoint.Contains A D) :
    excluded A ⊆ excluded D := by
  rintro a ha ⟨g,hg,hfix⟩
  exact ha ⟨g,hg,fun {_} [_] {_} hp => hfix (h hp)⟩

namespace Selection
variable (s : Selection D)
include s

theorem experiment_sub : Setup (ambient (model I u hu)) D
    (fun c => action I u hu c) Cubic.q (Cubic.orbit (shear I u hu)) :=
  narrower (experiment I u hu) s.sub

theorem ctx : Context D (action I u hu) :=
  ⟨s.experiment_sub.old,s.linear,s.closed,s.experiment_sub.keepC⟩

theorem small : (excluded D).Countable := by
  apply (bad_countable I u hu).mono
  intro a ha
  exact (exceptional_iff_orbit I u hu a).mpr (excluded_mono s.sub ha)

theorem admissible_shear : Admissible D (shear I u hu) := by
  simpa only [Cubic.orbit,pow_zero,pow_one] using admissible s.experiment_sub s.linear

theorem orbit (a : Dyadic.Field2) :
    SameOldOrbit D (shear I u hu) (action I u hu a) ↔ Avoids D (action I u hu a) := by
  have old := comparison_old I u hu s.linear
  simpa only [Cubic.orbit,pow_zero,pow_one] using
    (orbit_iff s.experiment_sub s.linear s.closed old a).trans
      (avoids_iff s.experiment_sub s.linear s.closed old a).symm

theorem swap (a : Dyadic.Field2) :
    SameOldOrbit D (shear I u hu) (action I u hu a) ↔
      ∃ g, ScalarJoint.Motion D (pairOp (shear I u hu) (action I u hu a)) g := by
  simpa only [Cubic.orbit,pow_zero,pow_one] using
    exact_orbit s.experiment_sub s.linear s.closed (comparison_old I u hu s.linear) a
theorem local_criterion (a : Dyadic.Field2) : SameOldOrbit D (shear I u hu) (action I u hu a) ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : D.has Z)
      (v : J → V I u hu), v ∉ Z → Transcendental (field s.ctx hz v) a :=
  (s.orbit a).trans (criterion_field s.ctx a)

theorem closed_over {a b : Dyadic.Field2} (ha : a ∈ excluded D)
    (hb : IsAlgebraic (through (Reconstruction.coefficients (action I u hu) D) a) b) :
    b ∈ excluded D :=
  (s.orbit b).not.mpr (dependent s.ctx ((s.orbit a).not.mp ha) hb)

theorem visible_all (a : Dyadic.Field2) : D.has (ScalarTerms.graph (action I u hu a)) ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : D.has Z)
      (v : J → V I u hu), v ∉ Z → a ∈ field s.ctx hz v :=
  (Reconstruction.coefficient_graph _ s.ctx.inside s.linear s.closed a).symm.trans
    (ScalarLocal.intersection s.ctx a)

theorem local_countable {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : D.has Z)
    {v : J → V I u hu} (hv : v ∉ Z) : (field s.ctx hz v : Set Dyadic.Field2).Countable :=
  s.small.mono (fun a h yes => avoids_excludes s.ctx hz ((s.orbit a).mp yes) hv h)

#print axioms bare_selection
#print axioms choose_tests
#print axioms small
#print axioms orbit
#print axioms swap
#print axioms local_criterion
#print axioms closed_over
#print axioms visible_all
#print axioms local_countable

end Selection
end Graviterra.Gaussian
end
