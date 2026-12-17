import TetraStereo.Combinatorics.FourLawQPrime

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

open Polynomial

variable {ζ : ℂ}

theorem transfer {P Q : ℚ[X]} (hn : 0 < N) (hζ : IsPrimitiveRoot ζ N)
    (e : aeval ζ P = aeval ζ Q) {u : ℕ} (hu : u.Coprime N) :
    aeval (ζ^u) P = aeval (ζ^u) Q := by
  have d := minpoly.dvd ℚ ζ (show aeval ζ (P-Q) = 0 by rw [map_sub,e,sub_self])
  rw [← cyclotomic_eq_minpoly_rat hζ hn,
    cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime u hu) hn] at d
  obtain ⟨R,hR⟩ := d
  rw [← sub_eq_zero,← map_sub,hR,map_mul,minpoly.aeval,zero_mul]

theorem as_poly (hn : 0 < N) (d : p ∣ N) (hζ : IsPrimitiveRoot ζ N)
    (hx : Rational x) (s : AddChar (ZMod p) ℂ) :
    ∃ P : ℚ[X], ∀ j : ℕ, aeval (ζ^j) P = coeff x (j • s) () := by
  haveI : NeZero N := ⟨hn.ne'⟩
  have roots (a : ZMod p) : ∃ k : ℕ, ζ^k = s a := by
    have e : s a ^ N = 1 := by
      have g : p • a = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
      obtain ⟨k,hk⟩ := d
      rw [hk,mul_comm,← s.map_nsmul_eq_pow,mul_smul,g,smul_zero,s.map_zero_eq_one]
    obtain ⟨k,_,hk⟩ := hζ.eq_pow_of_pow_eq_one e
    exact ⟨k,hk⟩
  choose k hk using roots
  choose r hr using hx
  refine ⟨∑ a, X ^ k a * C (r a ()), fun j => ?_⟩
  rw [map_sum]
  refine sum_congr rfl (fun a _ => ?_)
  simp only [map_mul,map_pow,aeval_X,aeval_C,AddChar.nsmul_apply,hr]
  rw [← pow_mul,mul_comm j,pow_mul,hk]
  simp

/-- A rational doubled-frequency identity propagates to all primitive
frequencies, including when the doubling orbit is a proper subgroup. -/
theorem propagate (hx : Rational x) (hy : Rational y)
    (e : coeff y (2 • s) () * coeff x s () ^ 2 =
      coeff x (2 • s) () * coeff y s () ^ 2)
    {u : ℕ} (hu : u.Coprime p) :
    coeff y (2 • (u • s)) () * coeff x (u • s) () ^ 2 =
      coeff x (2 • (u • s)) () * coeff y (u • s) () ^ 2 := by
  have pos := (Fact.out : p.Prime).pos
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z p :=
    ⟨_,Complex.isPrimitiveRoot_exp p pos.ne'⟩
  obtain ⟨P,hP⟩ := as_poly pos (dvd_refl p) hζ hx s
  obtain ⟨Q,hQ⟩ := as_poly pos (dvd_refl p) hζ hy s
  obtain ⟨R,hR⟩ := as_poly pos (dvd_refl p) hζ hx (2 • s)
  obtain ⟨T,hT⟩ := as_poly pos (dvd_refl p) hζ hy (2 • s)
  have t := transfer (P := T*P^2) (Q := R*Q^2) pos hζ (by
    rw [← pow_one ζ,map_mul,map_mul,map_pow,map_pow,hT,hR,hP,hQ]
    simpa using e) hu
  rw [map_mul,map_mul,map_pow,map_pow,hT,hR,hP,hQ,smul_comm u 2] at t
  exact t

assert_kernel_only propagate

end Mirror
end Spectral

end Law

end
end TetraStereo.Four
