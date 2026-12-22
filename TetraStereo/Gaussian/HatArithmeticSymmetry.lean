import TetraStereo.Gaussian.HatArithmeticClosed
import TetraStereo.Gaussian.HatArithmeticClassification

/-!
# Graviterra — reconstruction without assuming the predicate is named

For additive subgroups at a fixed finite arity, entropy closure and
invariance under center-linear involutions are equivalent to a square
system of homogeneous scalar equations. Every such subgroup therefore
has a scalar rank profile. Equality of profiles is equivalent to a
natural coordinate change taking one subgroup to the other.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Set Filter Extension ScalarTerms Reconstruction
attribute [local instance] Entropy.metric

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] (X Y : AddSubgroup (I → Space S))

local instance (priority := high) centerAction : Module (Center S) (Space S) := action S

def Reflective (X : AddSubgroup (I → Space S)) : Prop :=
  ∀ T : Module.End (Center S) (Space S), T*T = 1 → ∀ x ∈ X, T ∘ x ∈ X

def ClosedReflective (X : AddSubgroup (I → Space S)) : Prop :=
  IsClosed (X : Set (I → Space S)) ∧ Reflective X

omit [Fintype I] in
theorem reflective_iff : Reflective X ↔ Invariant (Center S) (X : Set (I → Space S)) := by
  have h : InAmbient (ambient S) (table S) := by intro J _ P hp; exact hp
  obtain ⟨u,v,p⟩ := doubling h
  have hp : Normalizer.Pair ⊤ (promote u p.up) (promote v p.down) :=
    ⟨trivial,trivial,LinearMap.ext fun x => LinearMap.congr_fun p.upzero x,
      LinearMap.ext fun x => LinearMap.congr_fun p.downzero x,
      LinearMap.ext fun x => LinearMap.congr_fun p.total x⟩
  exact ⟨fun he T => (Reflections.criterion X hp).mpr (fun g _ => he g) T trivial,
    fun he T _ => he T⟩

theorem admissible_iff : Admissible (X : Set (I → Space S)) ↔ ClosedReflective X := by
  unfold ClosedReflective Admissible
  rw [reflective_iff,Entropy.reconstruct X]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hc,h⟩
  exact ⟨⟨hc,fun T hT _ => h (promote T hT)⟩,h⟩

include d hn in
theorem equations_iff :
    Equations (Center S) (X : Set (I → Space S)) ↔ ClosedReflective X :=
  (square_system d hn).symm.trans (admissible_iff X)

include d hn in
theorem classified (hx : ClosedReflective X) (hy : ClosedReflective Y) :
    Equivalent (X : Set (I → Space S)) (Y : Set (I → Space S)) ↔
      ∀ a : Center S, rank (slice a (X : Set (I → Space S))) = rank (slice a (Y : Set (I → Space S))) :=
  classification d hn ((admissible_iff X).mpr hx) ((admissible_iff Y).mpr hy)

theorem gaussian_reflections (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    ∀ X : AddSubgroup (I → Space G),
      (Named (X : Set (I → Space G)) ↔ IsClosed (X : Set (I → Space G)) ∧ Entropy.Stable X) ∧
      (Equations (Center G) (X : Set (I → Space G)) ↔ ClosedReflective X) ∧
      ∀ Y : AddSubgroup (I → Space G), ClosedReflective X → ClosedReflective Y →
        (Equivalent (X : Set (I → Space G)) (Y : Set (I → Space G)) ↔
         ∀ a : Center G, rank (slice a (X : Set (I → Space G))) =
           rank (slice a (Y : Set (I → Space G)))) := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  have d := gaussian_dyadic J u hu
  have h := depth_diverges J u hu
  exact fun X => ⟨Entropy.reconstruct X,equations_iff d h X,fun Y => classified d h X Y⟩

#print axioms reflective_iff
#print axioms admissible_iff
#print axioms equations_iff
#print axioms classified
#print axioms gaussian_reflections

end Graviterra.Hat.Arithmetic.Vectors
