import TetraStereo.Gaussian.ScalarLocalIntersection
import TetraStereo.Gaussian.ScalarVisible
import TetraStereo.Gaussian.ScalarVectorOrbit

/-!
# Graviterra — visible scalars and exceptional scalars on the Gaussian space

Universal local predictability is global visibility. Existential local
predictability is failure of vector conjugacy to the shear. The second
locus is a countable union of relatively algebraically closed subfields,
each containing the first.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarLocal
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem context : Context (observed I u hu) (action I u hu) :=
  ⟨(experiment I u hu).old,(contains_observed I u hu).linear,
    (contains_observed I u hu).rankClosed,(experiment I u hu).keepC⟩

def exceptional := {a | ¬ good I u hu a}

theorem exceptional_iff (a : Dyadic.Field2) : a ∈ exceptional I u hu ↔
    ¬ Avoids (observed I u hu) (action I u hu a) :=
  (avoids_iff_good I u hu a).symm.not

theorem exceptional_iff_orbit (a : Dyadic.Field2) : a ∈ exceptional I u hu ↔
    ¬ SameOldOrbit (observed I u hu) (shear I u hu) (action I u hu a) :=
  (orbit_iff_good I u hu a).symm.not

theorem visible_intersection (a : Dyadic.Field2) : a ∈ visible I u hu ↔
    ∀ x : V I u hu, x ≠ 0 →
      a ∈ field (context I u hu) (bot_has (observed I u hu)) (fun _ : Unit => x) :=
  unary_intersection (context I u hu) a

theorem visible_all (a : Dyadic.Field2) : a ∈ visible I u hu ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : (observed I u hu).has Z)
      (v : J → V I u hu), v ∉ Z → a ∈ field (context I u hu) hz v :=
  ScalarLocal.intersection (context I u hu) a

theorem exceptional_some (a : Dyadic.Field2) : a ∈ exceptional I u hu ↔
    ∃ (J : Type) (_ : Fintype J) (Z : Set (J → V I u hu)) (hz : (observed I u hu).has Z)
      (v : J → V I u hu), v ∉ Z ∧ a ∈ field (context I u hu) hz v := by
  have H := context I u hu
  rw [exceptional_iff,criterion H.inside H.linear H.closed]
  push Not
  exact ⟨fun ⟨J,j,Z,hz,v,p,hv⟩ => ⟨J,j,Z,hz,v,hv,p⟩,
    fun ⟨J,j,Z,hz,v,hv,p⟩ => ⟨J,j,Z,hz,v,p,hv⟩⟩

theorem generic_iff (a : Dyadic.Field2) : good I u hu a ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → V I u hu)} (hz : (observed I u hu).has Z)
      (v : J → V I u hu), v ∉ Z → Transcendental (field (context I u hu) hz v) a :=
  (avoids_iff_good I u hu a).symm.trans (criterion_field (context I u hu) a)

theorem exceptional_closed {a b : Dyadic.Field2} (ha : a ∈ exceptional I u hu)
    (hb : IsAlgebraic (through (visible I u hu) a) b) : b ∈ exceptional I u hu :=
  (exceptional_iff I u hu b).mpr (dependent (context I u hu) ((exceptional_iff I u hu a).mp ha) hb)

theorem equivalent_points {a b : Dyadic.Field2}
    (hb : IsAlgebraic (through (visible I u hu) a) b)
    (ha : IsAlgebraic (through (visible I u hu) b) a) : good I u hu a ↔ good I u hu b :=
  not_iff_not.mp ⟨fun h => exceptional_closed I u hu h hb,
    fun h => exceptional_closed I u hu h ha⟩

def layer (a : Dyadic.Field2) := relative (through (visible I u hu) a)

theorem exceptional_union : exceptional I u hu =
    ⋃ a : exceptional I u hu, (layer I u hu a.val : Set Dyadic.Field2) := by
  ext b
  rw [mem_iUnion]
  exact ⟨fun h => ⟨⟨b,h⟩,mem_relative.mpr (algebraic_of_mem (through_point _ b))⟩,
    fun ⟨a,h⟩ => exceptional_closed I u hu a.property (mem_relative.mp h)⟩

theorem exceptional_fields :
    (exceptional I u hu).Countable ∧
    ∀ a ∈ exceptional I u hu, a ∈ layer I u hu a ∧
      visible I u hu ≤ layer I u hu a ∧
      relative (layer I u hu a) = layer I u hu a ∧
      (layer I u hu a : Set Dyadic.Field2) ⊆ exceptional I u hu := by
  refine ⟨bad_countable I u hu,fun a ha =>
    ⟨mem_relative.mpr (algebraic_of_mem (through_point _ _)),?_,relative_closed _,
      fun _ h => exceptional_closed I u hu ha (mem_relative.mp h)⟩⟩
  exact fun _ h => mem_relative.mpr (algebraic_of_mem (through_base _ _ h))

theorem collapse_iff : LocalAlgebraic (context I u hu) ↔
    ∀ a, good I u hu a ↔ Transcendental (visible I u hu) a := by
  rw [collapse]
  exact forall_congr' fun a => iff_congr (avoids_iff_good I u hu a) Iff.rfl

#print axioms visible_intersection
#print axioms visible_all
#print axioms exceptional_some
#print axioms generic_iff
#print axioms exceptional_closed
#print axioms equivalent_points
#print axioms exceptional_union
#print axioms exceptional_fields
#print axioms collapse_iff

end Graviterra.Gaussian
end
