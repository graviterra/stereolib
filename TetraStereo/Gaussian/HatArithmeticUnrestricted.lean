import TetraStereo.Gaussian.HatArithmeticResidueProfile
import TetraStereo.Gaussian.HatArithmeticSymmetry
import TetraStereo.Gaussian.HatArithmeticThresholds

/-!
# Graviterra — all invariant additive predicates in finite arity

On the original Gaussian arithmetic space, take an additive subgroup
of a finite tuple space preserved by all center-linear involutions.
Neither closedness nor arithmetic naming is required. An invertible
natural coordinate change identifies the subgroup with a product of
strict and weak scalar height cuts. The residue dimension profile
recovers the cuts including the membership of each boundary point.
Each statement treats one predicate at a time.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] (P Q : AddSubgroup (I → Space S))

local instance (priority := high) moduleOver : Module (Center S) (Space S) := action S

def IsThreshold (C : Set ℝ) :=
  (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ C = Iic r) ∨
  (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C = Iio r)

def profile [IsLocalRing (Center S)] (P : AddSubgroup (I → Space S)) (x : Space S) :=
  score (IsLocalRing.residue (Center S)) (P : Set (I → Space S)) x

def Realizes [IsLocalRing (Center S)] (P : AddSubgroup (I → Space S)) (C : I → Set ℝ) : Prop :=
  ∃ E : Coordinates S I, Natural E ∧
    (∀ x, x ∈ P ↔ ∀ i, height (E x i) ∈ C i) ∧
    ∀ x, profile P x = Nat.card {i // height x ∈ C i}

include d hn in
theorem threshold {A : Set (Space S)} (h : Part (Center S) A) :
    ∃ C, IsThreshold C ∧ A = {x | height x ∈ C} := by
  obtain ⟨r,hr,hr',ha|⟨hpos,ha⟩⟩ := unary_cuts d hn (show A.Nonempty from ⟨0,h.1⟩) h.2
  · exact ⟨Iic r,Or.inl ⟨r,hr,hr',rfl⟩,Set.ext ha⟩
  exact ⟨Iio r,Or.inr ⟨r,hpos,hr',rfl⟩,Set.ext ha⟩

section
variable [IsLocalRing (Center S)]
include d hn

theorem unrestricted (hp : Reflective P) : ∃ C : I → Set ℝ, (∀ i, IsThreshold (C i)) ∧
    Realizes P C := by
  obtain ⟨u,l,hu⟩ := free_vector d hn
  obtain ⟨E,K,hE,hK,he,hp'⟩ := normal_form (splitting d hn) (valuation d hn)
    (detect d hn) (Sequences.balls d hn) u l hu (IsLocalRing.residue (Center S))
    IsLocalRing.residue_surjective (fun _ => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp)
    P ((reflective_iff P).mp hp)
  choose C hc hk using fun i => threshold d hn (hK i)
  refine ⟨C,hc,E,hE,fun x => ?_,fun x => ?_⟩
  · simp only [he,hk,Set.mem_setOf_eq]
  have eq : {i | x ∈ K i} = {i | height x ∈ C i} := by
    ext i
    simp only [hk,Set.mem_setOf_eq]
  exact (hp' x).trans (congrArg (fun X : Set I => Nat.card X) eq)

theorem unrestricted_iff (hp : Reflective P) (hq : Reflective Q) :
    Equivalent (P : Set (I → Space S)) (Q : Set (I → Space S)) ↔
      ∀ x, profile P x = profile Q x := by
  obtain ⟨u,l,hu⟩ := free_vector d hn
  exact residue_profile (splitting d hn) (valuation d hn) (detect d hn) (Sequences.balls d hn)
    u l hu (IsLocalRing.residue (Center S)) IsLocalRing.residue_surjective
    (fun _ => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp) P Q
    ((reflective_iff P).mp hp) ((reflective_iff Q).mp hq)

end

theorem gaussian_unrestricted (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    letI : IsLocalRing (Center G) := gaussian_local J u hu
    ∀ P : AddSubgroup (I → Space G), Reflective P →
      (∃ C : I → Set ℝ, (∀ i, IsThreshold (C i)) ∧ Realizes P C) ∧
      ∀ Q : AddSubgroup (I → Space G), Reflective Q →
        (Equivalent (P : Set (I → Space G)) (Q : Set (I → Space G)) ↔
          ∀ x, profile P x = profile Q x) := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  letI : IsLocalRing (Center G) := gaussian_local J u hu
  have d := gaussian_dyadic J u hu
  have h := depth_diverges J u hu
  exact fun P hp => ⟨unrestricted d h P hp,fun Q => unrestricted_iff d h P Q hp⟩

#print axioms threshold
#print axioms unrestricted
#print axioms unrestricted_iff
#print axioms gaussian_unrestricted

end Graviterra.Hat.Arithmetic.Vectors
