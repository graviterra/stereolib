import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Graviterra — clearing denominators in a scalar presentation

A multiplicative set of scalars acts by units in the target ring.
When it clears the whole target, the target is a quotient of the
corresponding subring of any ambient ring in which those scalars
already have inverses.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function

variable {A F R : Type} [CommRing A] [CommRing F] [CommRing R]

def boundedFractions (i : A →+* F) (D : Submonoid A) : Subring F where
  carrier := {x | ∃ s ∈ D, ∃ a, i s * x = i a}
  zero_mem' := ⟨1,D.one_mem,0,by rw [mul_zero,map_zero]⟩
  one_mem' := ⟨1,D.one_mem,1,mul_one _⟩
  add_mem' := by
    rintro x y ⟨s,hs,a,ha⟩ ⟨t,ht,b,hb⟩
    refine ⟨s*t,D.mul_mem hs ht,t*a+s*b,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← ha,← hb]
    ring
  neg_mem' := by
    rintro x ⟨s,hs,a,ha⟩
    exact ⟨s,hs,-a,by rw [map_neg,mul_neg,ha]⟩
  mul_mem' := by
    rintro x y ⟨s,hs,a,ha⟩ ⟨t,ht,b,hb⟩
    exact ⟨s*t,D.mul_mem hs ht,a*b,by rw [map_mul,map_mul,← ha,← hb]; ring⟩

structure Presentation (i : A →+* F) (D : Submonoid A) (R : Type) [CommRing R] where
  inj : Injective i
  ambient : ∀ s ∈ D, IsUnit (i s)
  f : A →+* R
  unit : ∀ s ∈ D, IsUnit (f s)
  clear : ∀ z : R, ∃ s ∈ D, ∃ a, f s * z = f a

namespace Presentation

variable {i : A →+* F} {D : Submonoid A} (P : Presentation i D R)

def represents (x : boundedFractions i D) (z : R) :=
  ∀ s ∈ D, ∀ a, i s * x.val = i a → P.f s * z = P.f a

theorem sufficient {x : boundedFractions i D} {z : R} {s a : A} (hs : s ∈ D)
    (ha : i s * x.val = i a) (he : P.f s * z = P.f a) : P.represents x z := by
  intro t ht b hb
  have h : t*a = s*b := P.inj (by rw [map_mul,map_mul,← ha,← hb,mul_left_comm])
  apply (P.unit s hs).mul_left_cancel
  rw [mul_left_comm,he,← map_mul,h,map_mul]

theorem exists_rep (x : boundedFractions i D) : ∃ z : R, P.represents x z := by
  obtain ⟨s,hs,a,ha⟩ := x.property
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (P.unit s hs)
  exact ⟨v * P.f a,P.sufficient hs ha (by rw [← mul_assoc,hv,one_mul])⟩

def evaluate (x : boundedFractions i D) := (P.exists_rep x).choose

theorem spec (x : boundedFractions i D) : P.represents x (P.evaluate x) :=
  (P.exists_rep x).choose_spec

theorem unique {x : boundedFractions i D} {z : R} {s a : A} (hs : s ∈ D)
    (ha : i s * x.val = i a) (he : P.f s * z = P.f a) : P.evaluate x = z :=
  (P.unit s hs).mul_left_cancel ((P.spec x s hs a ha).trans he.symm)

def action : boundedFractions i D →+* R where
  toFun := P.evaluate
  map_zero' := P.unique D.one_mem (a := 0)
    (by rw [Subring.coe_zero,mul_zero,map_zero]) (by rw [mul_zero,map_zero])
  map_one' := P.unique D.one_mem (a := 1) (mul_one _) (mul_one _)
  map_add' x y := by
    obtain ⟨s,hs,a,ha⟩ := x.property
    obtain ⟨t,ht,b,hb⟩ := y.property
    apply P.unique (D.mul_mem hs ht) (a := t*a+s*b)
    · rw [Subring.coe_add,map_mul,map_add,map_mul,map_mul,← ha,← hb]
      ring
    rw [map_mul,map_add,map_mul,map_mul,← P.spec x s hs a ha,← P.spec y t ht b hb]
    ring
  map_mul' x y := by
    obtain ⟨s,hs,a,ha⟩ := x.property
    obtain ⟨t,ht,b,hb⟩ := y.property
    apply P.unique (D.mul_mem hs ht) (a := a*b)
    · rw [Subring.coe_mul,map_mul,map_mul,← ha,← hb]
      ring
    rw [map_mul,map_mul,← P.spec x s hs a ha,← P.spec y t ht b hb]
    ring

theorem onto : Surjective P.action := by
  intro z
  obtain ⟨s,hs,a,ha⟩ := P.clear z
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (P.ambient s hs)
  have h : i s * (v * i a) = i a := by rw [← mul_assoc,hv,one_mul]
  exact ⟨⟨_,s,hs,a,h⟩,P.unique hs h ha⟩

def iso : (boundedFractions i D ⧸ RingHom.ker P.action) ≃+* R :=
  RingHom.quotientKerEquivOfSurjective P.onto

#print axioms sufficient
#print axioms action
#print axioms onto
#print axioms iso

end Presentation
end Graviterra.Hat.Arithmetic
