import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

/-!
# Graviterra — lifting simple roots with a nil maximal ideal

No uniform nilpotence bound on the ideal is assumed. One Newton step
squares the divisibility of the error, so the nilpotence exponent of the
initial error suffices for a finite lift.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Coefficient

open Polynomial IsLocalRing

variable {R : Type} [CommRing R]

theorem first_order (p : R[X]) (x y : R) :
    y^2 ∣ p.eval (x+y) - (p.eval x + p.derivative.eval x * y) := by
  let I := Ideal.span ({y^2} : Set R)
  let f := Ideal.Quotient.mk I
  have h : (f y)^2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f (p.eval (x+y) - (p.eval x + p.derivative.eval x * y)) = 0
  rw [map_sub,map_add,map_mul,← eval_map_apply,map_add,
    eval_add_of_sq_eq_zero _ _ _ h,derivative_map,eval_map_apply,eval_map_apply,sub_self]

variable [IsLocalRing R]

theorem improve (p : R[X]) (x : R) (h : residue R (p.eval x) = 0)
    (hu : IsUnit (p.derivative.eval x)) :
    ∃ y : R, residue R y = residue R x ∧ p.eval x ^ 2 ∣ p.eval y := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  let z := -(p.eval x * a)
  have he : p.eval x + p.derivative.eval x * z = 0 := by
    rw [show z = -(p.eval x * a) from rfl,mul_neg,mul_left_comm,ha,mul_one,add_neg_cancel]
  have hd : p.eval x ∣ z := dvd_neg.mpr (dvd_mul_right _ _)
  have ht := first_order p x z
  rw [he,sub_zero] at ht
  refine ⟨x+z,?_,(pow_dvd_pow_of_dvd hd 2).trans ht⟩
  rw [map_add,show z = -(p.eval x * a) from rfl,map_neg,map_mul,h,zero_mul,neg_zero,add_zero]

theorem simple_lift (nil : ∀ x : R, residue R x = 0 → IsNilpotent x)
    (p : R[X]) (z : ResidueField R) (hp : (p.map (residue R)).eval z = 0)
    (hd : (p.derivative.map (residue R)).eval z ≠ 0) :
    ∃ y : R, residue R y = z ∧ p.eval y = 0 := by
  obtain ⟨x,rfl⟩ := residue_surjective z
  rw [eval_map_apply] at hp hd
  have steps (n : ℕ) :
      ∃ y : R, residue R y = residue R x ∧ p.eval x ^ (2^n) ∣ p.eval y := by
    induction n with
    | zero => exact ⟨x,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ih
      have hy' : residue R (p.eval y) = 0 := by
        rw [← eval_map_apply,hy,eval_map_apply,hp]
      have hu : IsUnit (p.derivative.eval y) := by
        rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,hy,eval_map_apply]
        exact hd
      obtain ⟨w,hw,hm⟩ := improve p y hy' hu
      refine ⟨w,hw.trans hy,?_⟩
      rw [pow_succ,pow_mul]
      exact (pow_dvd_pow_of_dvd he 2).trans hm
  obtain ⟨m,hm⟩ := nil _ hp
  obtain ⟨y,hy,he⟩ := steps m
  have hv := (pow_dvd_pow _ (show m < 2^m from Nat.lt_two_pow_self).le).trans he
  rw [hm,zero_dvd_iff] at hv
  exact ⟨y,hy,hv⟩

#print axioms first_order
#print axioms improve
#print axioms simple_lift

end Graviterra.Hat.Arithmetic.Coefficient
