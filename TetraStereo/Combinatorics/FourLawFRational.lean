import TetraStereo.Combinatorics.FourLawFRadius
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Factorization.Induction

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- Rational values allow Galois conjugation of each Fourier equation. -/
def Rational (x : G → I → ℂ) : Prop := ∀ a i, ∃ q : ℚ, x a i = (q : ℂ)

open Polynomial in
theorem Rational.unit (h : Rational x) (s : AddChar G ℂ) (i : I)
    {u : ℕ} (hu : u.Coprime (Fintype.card G))
    (nz : coeff x s i ≠ 0) : coeff x (u • s) i ≠ 0 := by
  classical
  let N := Fintype.card G
  have hn : 0 < N := Fintype.card_pos
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N :=
    ⟨_,Complex.isPrimitiveRoot_exp N hn.ne'⟩
  have roots (a : G) : ∃ j : ℕ, ζ^j = s a := by
    have hs : s a ^ N = 1 := by
      rw [← s.map_nsmul_eq_pow, show N • a = 0 from card_nsmul_eq_zero,s.map_zero_eq_one]
    obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one hs
    exact ⟨j,hj⟩
  choose j hj using roots
  choose r hr using h
  let P : ℚ[X] := ∑ a : G, X ^ (j a) * C (r a i)
  have ev (m : ℕ) : aeval (ζ ^ m) P = coeff x (m • s) i := by
    unfold P coeff
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [map_mul,map_pow,aeval_X,aeval_C,AddChar.nsmul_apply,hr]
    rw [← pow_mul,mul_comm m, pow_mul, hj]
    simp
  intro hz
  rw [← ev] at hz
  have dv := minpoly.dvd (ℚ) (ζ^u) hz
  rw [← cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime u hu) hn,
      cyclotomic_eq_minpoly_rat hζ hn] at dv
  apply nz
  have e := ev 1
  rw [pow_one,one_smul] at e
  rw [← e]
  obtain ⟨Q,hQ⟩ := dv
  rw [hQ,map_mul,minpoly.aeval,zero_mul]

assert_kernel_only Rational.unit

end Spectral

end Law

end
end TetraStereo.Four
