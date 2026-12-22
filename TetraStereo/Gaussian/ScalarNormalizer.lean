import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Graviterra — involutions and normalized reduced subrings

Everything here is internal ring arithmetic. There is no need for an
inverse for each nonzero element of the normalized subring. Excluding
square-zero elements is enough. The ambient additive group need only
have no two-torsion.
-/

namespace Graviterra.Normalizer

variable {R : Type*} [Ring R] {E D : Subring R} {p n a : R}

def Reduced (D : Subring R) : Prop := ∀ x ∈ D, x*x = 0 → x = 0

def Stable (E D : Subring R) : Prop :=
  ∀ g ∈ E, g*g = 1 → ∀ x ∈ D, g*x*g ∈ D

def NoTwo (R : Type*) [Ring R] : Prop := ∀ x : R, x+x = 0 → x = 0

structure Cross (E : Subring R) (p n : R) : Prop where
  diag : p ∈ E
  elem : n ∈ E
  proj : p*p = p
  out : p*n = n
  back : n*p = 0

variable (C : Cross E p n)
include C

lemma Cross.zero : n*n = 0 := by
  calc
    n*n = n*(p*n) := congrArg (n * ·) C.out.symm
    _ = 0 := by rw [← mul_assoc,C.back,zero_mul]

def reflection (p : R) := p+p-1

lemma Cross.reflect : reflection p ∈ E :=
  E.sub_mem (E.add_mem C.diag C.diag) E.one_mem

lemma Cross.square : reflection p * reflection p = 1 := by
  simp only [reflection,sub_mul,add_mul,mul_sub,mul_add,C.proj,mul_one,one_mul]
  abel

lemma Cross.left : reflection p * n = n := by
  rw [reflection,sub_mul,add_mul,one_mul,C.out,add_sub_cancel_right]

lemma Cross.right : n * reflection p = -n := by
  rw [reflection,mul_sub,mul_add,mul_one,C.back,zero_add,zero_sub]

lemma Cross.plus : (reflection p + n) * (reflection p + n) = 1 := by
  rw [add_mul,mul_add,mul_add,C.square,C.left,C.right,C.zero]
  abel

lemma Cross.minus : (reflection p - n) * (reflection p - n) = 1 := by
  rw [sub_mul,mul_sub,mul_sub,C.square,C.left,C.right,C.zero]
  abel

lemma Cross.central (fixed : ∀ g ∈ E, g*g = 1 → Commute a g) : Commute a n := by
  have f := fixed (reflection p) C.reflect C.square
  have g := fixed _ (E.add_mem C.reflect C.elem) C.plus
  have h := g.eq
  rw [mul_add,add_mul,f.eq] at h
  exact add_left_cancel h

lemma Cross.conj (h : Stable E D) (ha : a ∈ D) :
    (1+n)*a*(1-n) ∈ D ∧ (1-n)*a*(1+n) ∈ D := by
  have H := h _ C.reflect C.square a ha
  have m := h _ (E.sub_mem C.reflect C.elem) C.minus _ H
  have t := h _ (E.add_mem C.reflect C.elem) C.plus _ H
  rw [← mul_assoc,← mul_assoc,sub_mul,C.square,C.right,sub_neg_eq_add,mul_assoc,
    mul_sub,C.square,C.left] at m
  rw [← mul_assoc,← mul_assoc,add_mul,C.square,C.right,← sub_eq_add_neg,mul_assoc,
    mul_add,C.square,C.left] at t
  exact ⟨m,t⟩
omit C in
lemma eliminate (t : NoTwo R) (d : Reduced D) {x : R} (hx : x+x ∈ D)
    (h : x*x = 0) : x = 0 := by
  apply t
  apply d _ hx
  simp only [add_mul,mul_add,h,zero_add]

lemma Cross.sandwich (t : NoTwo R) (d : Reduced D) (h : Stable E D) (ha : a ∈ D) :
    n*a*n = 0 := by
  obtain ⟨hp,hm⟩ := C.conj h ha
  apply eliminate t d
  · have e : n*a*n + n*a*n = a+a - ((1+n)*a*(1-n) + (1-n)*a*(1+n)) := by
      noncomm_ring
    rw [e]
    exact D.sub_mem (D.add_mem ha ha) (D.add_mem hp hm)
  rw [← mul_assoc,← mul_assoc,mul_assoc (n*a),C.zero,mul_zero,zero_mul,zero_mul]

theorem Cross.commutes (t : NoTwo R) (d : Reduced D) (h : Stable E D) (ha : a ∈ D) :
    Commute a n := by
  obtain ⟨hp,hm⟩ := C.conj h ha
  have eq : n*a-a*n = 0 := by
    apply eliminate t d
    · have e : n*a-a*n + (n*a-a*n) = (1+n)*a*(1-n) - (1-n)*a*(1+n) := by
        noncomm_ring
      rw [e]
      exact D.sub_mem hp hm
    have hh := C.sandwich t d h ha
    have hy := C.sandwich t d h (D.mul_mem ha ha)
    rw [sub_mul,mul_sub,mul_sub,← mul_assoc,hh,zero_mul,← mul_assoc,mul_assoc n a,hy,
      ← mul_assoc,mul_assoc a n,C.zero,mul_zero,zero_mul,← mul_assoc,mul_assoc a n,
      mul_assoc a,hh,mul_zero]
    abel
  exact (sub_eq_zero.mp eq).symm

#print axioms Cross.central
#print axioms Cross.conj
#print axioms Cross.sandwich
#print axioms Cross.commutes

end Graviterra.Normalizer
