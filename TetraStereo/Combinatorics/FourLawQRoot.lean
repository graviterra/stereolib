import TetraStereo.Combinatorics.FourLawQGalois

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

/-- A unit of the odd conductor can be chosen with a prescribed increment
p times another unit. This detects torsion invisible over the p-th roots. -/
theorem choose_unit (p N : ℕ) (hn : N ≠ 0) (odd : ¬ 2 ∣ N) :
    ∃ k : ℕ, k.Coprime N ∧ (p*k+1).Coprime N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,by simp,by simp⟩
  | prime_pow q b hq hb =>
    by_cases h : q ∣ p*1+1
    · have n2 : ¬ q ∣ 2 := by
        intro e
        have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e
        exact odd (eq ▸ dvd_pow_self q hb.ne')
      refine ⟨2,hq.coprime_pow_of_not_dvd n2,hq.coprime_pow_of_not_dvd ?_⟩
      intro e
      have d := Nat.dvd_sub (dvd_mul_of_dvd_left h 2) e
      rw [show (p*1+1)*2-(p*2+1)=1 by omega] at d
      exact hq.ne_one (Nat.eq_one_of_dvd_one d)
    exact ⟨1,by simp,hq.coprime_pow_of_not_dvd h⟩
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,h,g⟩ := ia (by omega) (fun d => odd (dvd_mul_of_dvd_left d _))
    obtain ⟨v,i,j⟩ := ib (by omega) (fun d => odd (dvd_mul_of_dvd_right d _))
    obtain ⟨r,ru,rv⟩ := Nat.chineseRemainder co u v
    exact ⟨r,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans h,rv.gcd_eq.trans i⟩,
      Nat.coprime_mul_iff_right.mpr ⟨((ru.mul_left p).add_right 1).gcd_eq.trans g,
        ((rv.mul_left p).add_right 1).gcd_eq.trans j⟩⟩

open Polynomial

/-- Galois descent of an odd-order ratio. -/
theorem descent (hx : Rational x) (hy : Rational y) (nz : coeff x s () ≠ 0)
    (hn : 0 < N) (d : p ∣ N) (odd : ¬2 ∣ N) {r : ℂ}
    (root : r^N = 1) (e : coeff y s () = r * coeff x s ()) : r^p = 1 := by
  haveI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z N :=
    ⟨_,Complex.isPrimitiveRoot_exp N hn.ne'⟩
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one root
  obtain ⟨P,hP⟩ := as_poly hn d hζ hx s
  obtain ⟨Q,hQ⟩ := as_poly hn d hζ hy s
  obtain ⟨k,hk,hu⟩ := choose_unit p N hn.ne' odd
  have eq := transfer (P := Q) (Q := X^j*P) hn hζ (by
    rw [← pow_one ζ,hQ,map_mul,map_pow,aeval_X,hP,one_smul,pow_one,hj];exact e) hu
  have fixs : (p*k+1) • s = s := by
    have kill := killed s
    rw [ZMod.card] at kill
    rw [succ_nsmul,mul_comm,mul_smul,kill,nsmul_zero,zero_add]
  rw [hQ,map_mul,map_pow,aeval_X,hP,fixs,pow_right_comm,hj,e] at eq
  have a := mul_right_cancel₀ nz eq
  rw [pow_succ] at a
  have ne : r ≠ 0 := by intro z;rw [z,zero_pow hn.ne'] at root;exact zero_ne_one root
  have h : r^(p*k) = 1 := mul_right_cancel₀ ne (by rw [one_mul];exact a.symm)
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (hk.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr root)).symm.dvd_of_dvd_mul_right
    (orderOf_dvd_iff_pow_eq_one.mpr h)

assert_kernel_only descent

end Mirror
end Spectral

end Law

end
end TetraStereo.Four
