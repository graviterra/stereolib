import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Graviterra — finite square tests for intrinsic integrality

The equation y² = 1 + 8x² always admits roots to arbitrary finite
precision when x is integral. In the reverse direction a single
congruence at precision 2j+3 forces divisibility by the denominator 2^j.
-/

namespace Graviterra.Hat.Arithmetic

theorem odd_root (x : ℤ) (n : ℕ) :
    ∃ a t : ℤ, (1+2*a)^2 - (1+8*x^2) = 2^(n+3)*t := by
  induction n with
  | zero => exact ⟨0,-x^2,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,t,h⟩ := ih
    refine ⟨a-2^(n+1)*t,2^n*t^2-a*t,?_⟩
    calc
      _ = (1+2*a)^2 - (1+8*x^2) -
          2^(n+3)*t*(1+2*a) + 2^(2*n+4)*t^2 := by ring
      _ = _ := by rw [h]; ring

theorem finite_root (x : ℤ) (n : ℕ) :
    ∃ y : ℤ, (2:ℤ)^n ∣ y^2 - (1+8*x^2) := by
  obtain ⟨a,t,h⟩ := odd_root x n
  exact ⟨1+2*a,(pow_dvd_pow _ (Nat.le_add_right n 3)).trans ⟨t,h⟩⟩

private theorem parity (x y : ZMod 16)
    (h : y^2 = 4+8*x^2 ∨ y^2 = 8*x^2) : 8*x = 0 ∧ 8*y = 0 := by
  revert x y
  decide

private theorem even_of_eight (x : ℤ) (h : 8*(x : ZMod 16) = 0) : (2:ℤ) ∣ x := by
  have hd : (8:ℤ)*2 ∣ 8*x := by
    have h' : ((8*x : ℤ) : ZMod 16) = 0 := by push_cast; exact h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp h'
  exact (mul_dvd_mul_iff_left (by decide : (8:ℤ) ≠ 0)).mp hd

theorem square_divides (j : ℕ) (x y : ℤ)
    (h : (2:ℤ)^(2*j+3) ∣ y^2 - ((2^j)^2 + 8*x^2)) : (2:ℤ)^j ∣ x := by
  induction j generalizing x y with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ j ih =>
    have hd : (16:ℤ) ∣ y^2 - ((2^(j+1))^2 + 8*x^2) :=
      (pow_dvd_pow (2:ℤ) (show 4 ≤ 2*(j+1)+3 by omega)).trans h
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
    push_cast at he
    have hu : ((2 : ZMod 16)^(j+1))^2 = 4 ∨ ((2 : ZMod 16)^(j+1))^2 = 0 := by
      cases j with
      | zero => exact Or.inl (by decide)
      | succ j =>
        right
        rw [pow_add (2:ZMod 16) j 2,mul_pow,show ((2:ZMod 16)^2)^2 = 0 by decide,mul_zero]
    have hp := parity (x : ZMod 16) (y : ZMod 16) (by
      rcases hu with h'|h'
      · left
        rw [h'] at he
        exact sub_eq_zero.mp he
      right
      rw [h',zero_add] at he
      exact sub_eq_zero.mp he)
    obtain ⟨u,rfl⟩ := even_of_eight x hp.1
    obtain ⟨v,rfl⟩ := even_of_eight y hp.2
    rw [pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)]
    apply ih u v
    apply (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp
    rw [show 4 * (2:ℤ)^(2*j+3) = 2^(2*(j+1)+3) by ring,
      show 4*(v^2 - ((2^j)^2 + 8*u^2)) = (2*v)^2 - ((2^(j+1))^2 + 8*(2*u)^2) by ring]
    exact h

#print axioms finite_root
#print axioms square_divides

end Graviterra.Hat.Arithmetic
