import TetraStereo.Gaussian.ScalarCorners
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Graviterra — involutions generate every corner

Two opposite square-zero elements with complementary products suffice
for generation by involutions as a ring. No division by two is necessary.
Consequently a componentwise action on tuples preserves an additive
subgroup exactly when the involutions of the action do so.
-/

namespace Graviterra.Hat.Arithmetic.Reflections

open Normalizer

variable {A : Type*} [Ring A] {E D : Subring A} {u v a t : A}

def Includes (E D : Subring A) : Prop := ∀ g ∈ E, g*g = 1 → g ∈ D

theorem Includes.cross (h : Includes E D) (p : Cross E a t) : t ∈ D := by
  have ht := D.sub_mem (h _ (E.add_mem p.reflect p.elem) p.plus) (h _ p.reflect p.square)
  rwa [add_sub_cancel_left] at ht

theorem Includes.row (h : Includes E D) (p : Pair E u v) (ht : t ∈ E) :
    u*v*t ∈ D := by
  have h₁ := D.mul_mem (h.cross (p.inject p.up p.right ht)) (h.cross p.flip.cross)
  have h₂ := h.cross (p.inject p.flip.cross.diag (show v*u*(u*v) = 0 by
    rw [mul_assoc,p.right,mul_zero]) ht)
  have he := D.add_mem h₁ h₂
  rwa [mul_assoc (u*v*t),← mul_add,p.total,mul_one] at he

theorem generated (p : Pair E u v) : E ≤ D ↔ Includes E D := by
  refine ⟨fun h _ hg _ => h hg,?_⟩
  intro h T ht
  have he := D.add_mem (h.row p ht) (h.row p.flip ht)
  rwa [← add_mul,p.total,one_mul] at he

variable {V R I : Type} [CommRing R] [AddCommGroup V] [Module R V]

def keeps (R : Type) [CommRing R] [Module R V] (X : AddSubgroup (I → V)) :
    Subring (Module.End R V) where
  carrier := {T | ∀ x ∈ X, T ∘ x ∈ X}
  zero_mem' := fun _ _ => X.zero_mem
  one_mem' := fun _ hx => hx
  mul_mem' := fun {_ _} hf hg x hx => hf _ (hg x hx)
  add_mem' := fun {_ _} hf hg x hx => X.add_mem (hf x hx) (hg x hx)
  neg_mem' := fun {_} hf x hx => X.neg_mem (hf x hx)

theorem criterion (X : AddSubgroup (I → V)) {E : Subring (Module.End R V)} {u v}
    (p : Pair E u v) :
    (∀ T ∈ E, ∀ x ∈ X, T ∘ x ∈ X) ↔ ∀ T ∈ E, T*T = 1 → ∀ x ∈ X, T ∘ x ∈ X :=
  generated (D := keeps R X) p

#print axioms Includes.row
#print axioms generated
#print axioms criterion

end Graviterra.Hat.Arithmetic.Reflections
