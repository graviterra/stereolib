import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Graviterra — regularity of the commutant of a separable operator

In any algebra, a generalized inverse of a map commuting with a separable
operator can be replaced by one commuting with that operator. This is the
constant-pivot requirement in the primary polynomial reduction, applied
to the old matrix algebra and a transposed companion.
-/

noncomputable section
namespace Graviterra.Primary.Separable
open Polynomial

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

theorem commute_eval {x u : R} (h : Commute x u) (p : K[X]) :
    Commute x (aeval u p) := by
  rw [aeval_eq_sum_range]
  change x * _ = _ * x
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (h.pow_right i).eq]

/-- A divided difference evaluated by left and right multiplication.
The second identity explains the derivative normalization. -/
theorem divided (u b : R) (p : K[X]) :
    ∃ c : R, u*c - c*u = aeval u p * b - b * aeval u p ∧
      ∀ x : R, Commute x u → x*b*x = x → x*c*x = aeval u (derivative p) * x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hc, hc'⟩ := hp
    obtain ⟨d, hd, hd'⟩ := hq
    refine ⟨c+d, ?_, ?_⟩
    · rw [map_add]
      calc
        _ = (u*c-c*u) + (u*d-d*u) := by noncomm_ring
        _ = _ := by rw [hc, hd]; noncomm_ring
    · intro x hx h
      rw [mul_add, add_mul, hc' x hx h, hd' x hx h, map_add, map_add, add_mul]
  | monomial n a =>
    induction n with
    | zero =>
      change ∃ c : R, u*c - c*u = aeval u (C a) * b - b * aeval u (C a) ∧ _
      refine ⟨0, ?_, ?_⟩
      · simp [Algebra.commutes a b]
      · intro x _ _
        rw [show monomial 0 a = C a by rfl, derivative_C]
        simp
    | succ n ih =>
      rw [← X_mul_monomial]
      obtain ⟨c, hc, hc'⟩ := ih
      let q := monomial n a
      change u*c - c*u = aeval u q * b - b * aeval u q at hc
      change ∀ x : R, Commute x u → x*b*x = x → x*c*x = aeval u (derivative q) * x at hc'
      have hq := (commute_eval (Commute.refl u) q).eq
      refine ⟨u*c + b * aeval u q, ?_, ?_⟩
      · rw [map_mul, aeval_X]
        change _ = u * aeval u q * b - b * (u * aeval u q)
        calc
          _ = u*(u*c-c*u) + u*(b*aeval u q) - b*(aeval u q*u) := by noncomm_ring
          _ = _ := by rw [hc, ← hq]; noncomm_ring
      · intro x hx h
        have he := (commute_eval hx q).eq
        rw [derivative_mul, derivative_X, one_mul, map_add, map_mul, aeval_X]
        change _ = (aeval u q + u * aeval u (derivative q)) * x
        calc
          _ = u*(x*c*x) + x*b*x*aeval u q := by
            rw [mul_add, add_mul, ← mul_assoc x u, hx.eq, mul_assoc u x c,
              mul_assoc u (x*c), ← mul_assoc x b, mul_assoc (x*b),
              ← he, ← mul_assoc (x*b)]
          _ = _ := by rw [hc' x hx h, h, he]; noncomm_ring

theorem regular_inverse {u x b : R} {p : K[X]}
    (hp : IsCoprime p (derivative p)) (hu : aeval u p = 0)
    (hx : Commute x u) (hb : x*b*x = x) :
    ∃ y : R, Commute u y ∧ x*y*x = x := by
  obtain ⟨c, hc, hc'⟩ := divided u b p
  have he : u*c = c*u := by
    apply sub_eq_zero.mp
    rw [hc, hu, zero_mul, mul_zero, sub_zero]
  obtain ⟨a, d, had⟩ := hp
  have h : aeval u d * aeval u (derivative p) = 1 := by
    have := congrArg (aeval u) had
    rwa [map_add, map_mul, map_mul, hu, mul_zero, zero_add, map_one] at this
  refine ⟨aeval u d * c, (commute_eval (Commute.refl u) d).mul_right he, ?_⟩
  rw [← mul_assoc, (commute_eval hx d).eq, mul_assoc (aeval u d) x c,
    mul_assoc (aeval u d), hc' x hx hb, ← mul_assoc, h, one_mul]

theorem regular_centralizer {u : R} {p : K[X]}
    (hp : IsCoprime p (derivative p)) (hu : aeval u p = 0)
    (hr : ∀ x : R, ∃ b, x*b*x = x) :
    ∀ x ∈ Subring.centralizer ({u} : Set R),
      ∃ y ∈ Subring.centralizer ({u} : Set R), x*y*x = x := by
  intro x hx
  obtain ⟨b, hb⟩ := hr x
  have hc : Commute u x := Subring.mem_centralizer_iff.mp hx u rfl
  obtain ⟨y, hy, he⟩ := regular_inverse hp hu hc.symm hb
  exact ⟨y, Subring.mem_centralizer_iff.mpr (by rintro _ rfl; exact hy.eq), he⟩

end Graviterra.Primary.Separable

#print axioms Graviterra.Primary.Separable.divided
#print axioms Graviterra.Primary.Separable.regular_centralizer
