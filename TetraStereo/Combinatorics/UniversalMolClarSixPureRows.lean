import TetraStereo.Combinatorics.UniversalMolClarPin

/-! # Equality in the real pairing inequality

Use a real scalar target and an arbitrary vector of competitor
coefficients on each row. Equality of squared lengths and a
single real pairing gives exact proportionality, even for
complex competitors of arbitrary column count.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} {r : ℕ} {a : H → ℂ} {b : Fin r → H → ℂ}

structure Balanced (a : H → ℂ) (b : Fin r → H → ℂ) : Prop where
  real : ∀ p, conj (a p) = a p
  mass : ∀ p, ∑ i, square (b i p) = square (a p)

def gap (a : H → ℂ) (b : Fin r → H → ℂ) (p q : H) :=
  dot (a p) (a q) - ∑ i, dot (b i p) (b i q)

theorem gap_swap (a : H → ℂ) (b : Fin r → H → ℂ) (p q : H) :
    gap a b p q = gap a b q p := by
  have e (x y : ℂ) : dot x y = dot y x := add_comm _ _
  rw [gap,gap,e (a p)]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => e _ _)

namespace Balanced
variable {p q t : H} (h : Balanced a b)
include h

theorem factor (e : gap a b p q = 0) (i : Fin r) :
    a p * b i q = a q * b i p := by
  apply sub_eq_zero.mp
  apply RealTarget.zero_terms (fun j => a p * b j q - a q * b j p) _ i
  have f (j) : square (a p * b j q - a q * b j p) =
      a p ^ 2 * square (b j q) + a q ^ 2 * square (b j p) -
      a p * a q * dot (b j p) (b j q) := by
    simp only [square,dot,map_sub,map_mul,h.real]
    ring
  simp only [f,sum_sub_distrib,sum_add_distrib,←mul_sum,h.mass,←(sub_eq_zero.mp e)]
  simp only [square,dot,h.real]
  ring

theorem inactive (z : a p = 0) (i : Fin r) : b i p = 0 := by
  have e := h.mass p
  rw [z,show square 0 = 0 from zero_mul _] at e
  exact RealTarget.zero_terms _ e i

theorem source (u : gap a b p q ≠ 0) : a p ≠ 0 := by
  intro z
  apply u
  simp only [gap,dot,h.inactive z,z,map_zero,zero_mul,mul_zero,add_zero,sum_const_zero,sub_zero]

theorem target (u : gap a b p q ≠ 0) : a q ≠ 0 :=
  h.source (q := p) (by rw [gap_swap];exact u)

theorem diagonal (p : H) : gap a b p p = 0 := by
  have d (x : ℂ) : dot x x = square x + square x := rfl
  simp only [gap,d,sum_add_distrib,h.mass,sub_self]

theorem trans (n : a t ≠ 0) (p0 : gap a b p t = 0) (q0 : gap a b q t = 0) :
    gap a b p q = 0 := by
  have f (i) : a t * conj (b i p) = a p * conj (b i t) := by
    simpa only [map_mul,h.real] using congrArg conj (h.factor p0 i).symm
  have g (i) : a t * conj (b i q) = a q * conj (b i t) := by
    simpa only [map_mul,h.real] using congrArg conj (h.factor q0 i).symm
  have d (i) : a t ^ 2 * dot (b i p) (b i q) =
      2 * a p * a q * square (b i t) := by
    rw [pow_two,dot,mul_add,mul_mul_mul_comm (a t) (a t),mul_mul_mul_comm (a t) (a t),
      ←h.factor p0 i,←h.factor q0 i,f,g,square]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  rw [gap,mul_sub,mul_sum]
  simp only [d,←mul_sum,h.mass]
  simp only [square,dot,h.real]
  ring

assert_kernel_only factor
assert_kernel_only trans
end Balanced
end
end TetraStereo.Clar.Six.Pure
