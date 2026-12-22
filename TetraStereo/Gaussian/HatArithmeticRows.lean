import TetraStereo.Gaussian.HatArithmeticExtension
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Graviterra — reconstructing a tuple orbit by scalar equations

An endomorphism of an injective module can send one tuple to another
exactly when every homogeneous scalar equation propagates to the target.
One generating tuple therefore identifies the predicates reconstructed
from scalar-linear endomorphisms alone.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype I]

def row (x : I → V) : (I → R) →ₗ[R] V where
  toFun a := ∑ i, a i • x i
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem row_comp (T : Module.End R V) (x : I → V) (a : I → R) :
    row (T ∘ x) a = T (row x a) := by
  change (∑ i, a i • T (x i)) = T (∑ i, a i • x i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul T _ _).symm

def Hull (R : Type) [CommRing R] [Module R V] (P : Set (I → V)) : Set (I → V) :=
  {y | ∀ a : I → R, (∀ x ∈ P, row x a = 0) → row y a = 0}

def Invariant (R : Type) [CommRing R] [Module R V] (P : Set (I → V)) : Prop :=
  ∀ T : Module.End R V, ∀ x ∈ P, T ∘ x ∈ P

namespace Tests
variable (H : Tests R V)
include H

theorem orbit (x y : I → V) :
    (∃ T : Module.End R V, T ∘ x = y) ↔ ∀ a : I → R, row x a = 0 → row y a = 0 := by
  constructor
  · rintro ⟨T,rfl⟩ a ha
    rw [row_comp,ha,map_zero]
  intro h
  have hp : Single (LinearMap.range ((row (R := R) x).prod (row y))) := by
    rintro z ⟨a,ha⟩
    have hy : row y a = z := congrArg Prod.snd ha
    exact hy.symm.trans (h a (congrArg Prod.fst ha))
  obtain ⟨T,hT⟩ := H.graph_extension hp
  refine ⟨T,funext fun i => ?_⟩
  classical
  let a : I → R := fun j => if j = i then 1 else 0
  have e (v : I → V) : row v a = v i := by
    change (∑ j, a j • v j) = v i
    simp [a,ite_smul]
  exact (congrArg T (e x).symm).trans ((hT (row x a) (row y a) ⟨a,rfl⟩).trans (e y))

theorem fixed (P : Set (I → V)) (x : I → V) (hx : x ∈ P)
    (hgen : ∀ y ∈ P, ∀ a : I → R, row x a = 0 → row y a = 0) :
    Invariant R P ↔ P = Hull R P := by
  constructor
  · intro hp
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy a ha
      exact ha y hy
    intro y hy
    obtain ⟨T,rfl⟩ := (H.orbit x y).mpr (fun a ha => hy a fun z hz => hgen z hz a ha)
    exact hp T x hx
  intro he T y hy
  apply he.symm.subset
  intro a ha
  rw [row_comp,ha y hy,map_zero]

#print axioms orbit
#print axioms fixed

end Tests
end Graviterra.Hat.Arithmetic.Extension
