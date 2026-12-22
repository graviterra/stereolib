import TetraStereo.Gaussian.ScalarPhysical
import TetraStereo.Gaussian.ScalarAllOperators

/-!
# Graviterra — an exchange theorem for exactly the covariant inputs

A vector similarity over the original completed covariant inputs alone
already implies existence of a joint involution respecting arbitrary
component choices from this family and all frame selectors. We assert
existence of an involution, without any extension claim for the given map.
-/

noncomputable section
namespace Graviterra.Gaussian.Physical

open Function Set Hat Shear ScalarTerms ScalarTable ScalarJoint ScalarChain Fold
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

local notation "W" => V G u hu
local notation "U" => shear G u hu
local notation "M" => action G u hu
local notation "C" => covariant u hu
local notation "E" => separate u hu
variable [Module ℚ (V G u hu)]

def Swaps (c : Dyadic.Field2) (j : W ≃ₗ[ℚ] W) : Prop :=
  Motion E (pairOp U (M c)) j

theorem exchanged (c : Dyadic.Field2) :
    SameOldOrbit C U (M c) ↔ ∃ j, Swaps u hu c j := by
  have a : c ∈ excluded C ↔ c ∈ excluded E := by rw [(same_bad u hu).1]
  exact (not_iff_not.mp a).trans ((sep u hu).swap c)

theorem upgraded (c : Dyadic.Field2) :
    Embeds C (M c) U ↔ ∃ j, Swaps u hu c j := by
  have s := cov u hu
  have a := orbit_tests s.experiment_sub.old s.linear s.closed s.admissible_shear
    (s.experiment_sub.ordinary.has c)
  exact a.vectors.symm.trans (exchanged u hu c)

theorem between {D : Old W} (up : ScalarJoint.Contains C D) (down : ScalarJoint.Contains D E) (c : Dyadic.Field2) :
    SameOldOrbit D U (M c) ↔ ∃ j, Swaps u hu c j := by
  constructor
  · rintro ⟨j,h,f⟩
    exact (exchanged u hu c).mp ⟨j,h,fun {_} [_] {_} hp => f (up hp)⟩
  rintro ⟨j,h⟩
  have t := motion_interchange h
  exact ⟨j,t.forward,fun {_} [_] {_} hp => t.fixed (down hp)⟩

variable {u hu} {c : Dyadic.Field2} {j : V G u hu ≃ₗ[ℚ] V G u hu}

theorem Swaps.regular (h : Swaps u hu c j) (k : G) (x : W) :
    j (left u hu k x) = left u hu k (j x) :=
  (motion_interchange h).commutes (readings.frames G u hu (fun i => some (k⁻¹*i))) x

theorem Swaps.preserves (h : Swaps u hu c j) (g : G) (p : Shear.Test) :
    j '' sensor u hu g p = sensor u hu g p := by
  have t := motion_interchange h
  have hf (v) : v ∈ sensor u hu g p ↔ j v ∈ sensor u hu g p :=
    t.fixed (readings.into_many u hu request (has_sensor u hu (g,p))) (fun _ => v)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact (hf v).mp hv
  exact fun v hv => ⟨_,(hf v).mp hv,t.twice v⟩

theorem Swaps.reverses (h : Swaps u hu c j) :
    centerAt j U ∧ ¬ centerAt j (M c) ∧
    ¬ ∀ T ∈ arithmeticOperators G u hu, j ∘ T ∘ j.symm ∈ arithmeticOperators G u hu := by
  have t := motion_interchange h
  exact ⟨(centerAt_iff j t.forward).mpr (central_ordinary G u hu c),
    fun a => noncentral_shear G u hu ((centerAt_iff j t.backward).mp a),
    obstruction G u hu c j.toEquiv t.forward⟩

theorem main (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) :
    letI := scalars G u hu
    Fintype.card G = 168 ∧ (excluded (covariant u hu)).Countable ∧
    ∀ c, Gap (ranked (model G u hu)) (action G u hu c) (shear G u hu) ∧
      (c ∉ excluded (covariant u hu) ↔ ∃ j, Swaps u hu c j) ∧
      (Embeds (covariant u hu) (action G u hu c) (shear G u hu) ↔ ∃ j, Swaps u hu c j) := by
  letI := scalars G u hu
  exact ⟨Binary.order,(cov u hu).small,fun c => ⟨ordinary_gap G u hu c,
    not_not.trans (exchanged u hu c),upgraded u hu c⟩⟩

#print axioms exchanged
#print axioms upgraded
#print axioms between
#print axioms Swaps.regular
#print axioms Swaps.preserves
#print axioms Swaps.reverses
#print axioms main

end Graviterra.Gaussian.Physical
end
