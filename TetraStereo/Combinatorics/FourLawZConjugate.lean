import TetraStereo.Combinatorics.FourLawYChannels

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

open Polynomial Mirror
variable {ζ : ℂ} {N : ℕ}

theorem represent (hn : 0 < N) (d : N • s = 0) (hζ : IsPrimitiveRoot ζ N)
    (hx : Rational x) (i : I) :
    ∃ P : ℚ[X], ∀ j : ℕ, aeval (ζ^j) P = coeff x (j • s) i := by
  haveI : NeZero N := ⟨hn.ne'⟩
  have roots (a : G) : ∃ k : ℕ, ζ^k = s a := by
    have e : s a ^ N = 1 := by rw [← AddChar.nsmul_apply,d,AddChar.zero_apply]
    obtain ⟨k,_,hk⟩ := hζ.eq_pow_of_pow_eq_one e
    exact ⟨k,hk⟩
  choose k hk using roots
  choose r hr using hx
  refine ⟨∑ a, X ^ k a * C (r a i), fun j => ?_⟩
  rw [map_sum]
  refine sum_congr rfl (fun a _ => ?_)
  simp only [map_mul,map_pow,aeval_X,aeval_C,AddChar.nsmul_apply,hr]
  rw [← pow_mul,mul_comm j,pow_mul,hk]
  simp

theorem conjugate (hx : Rational x) (hy : Rational y) (hn : 0 < N)
    (d : N • s = 0) {i : I} {r : ℂ}
    (root : r^N = 1) (e : coeff y s i = r * coeff x s i)
    {u : ℕ} (hu : u.Coprime N) :
    coeff y (u • s) i = r^u * coeff x (u • s) i := by
  haveI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z N :=
    ⟨_,Complex.isPrimitiveRoot_exp N hn.ne'⟩
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one root
  obtain ⟨P,hP⟩ := represent hn d hζ hx i
  obtain ⟨Q,hQ⟩ := represent hn d hζ hy i
  have eq := Mirror.transfer (P := Q) (Q := X^j*P) hn hζ (by
    rw [← pow_one ζ,hQ,map_mul,map_pow,aeval_X,hP,one_smul,pow_one,hj];exact e) hu
  rw [hQ,map_mul,map_pow,aeval_X,hP,pow_right_comm,hj] at eq
  exact eq

theorem survives (hx : Rational x) (hn : 0 < N) (d : N • s = 0)
    {i : I} (nz : coeff x s i ≠ 0) {u : ℕ} (hu : u.Coprime N) :
    coeff x (u • s) i ≠ 0 := by
  haveI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z N :=
    ⟨_,Complex.isPrimitiveRoot_exp N hn.ne'⟩
  obtain ⟨P,hP⟩ := represent hn d hζ hx i
  intro e
  have v := minpoly.dvd ℚ _ (show aeval (ζ^u) P = 0 by rw [hP,e])
  rw [← cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime u hu) hn,
    cyclotomic_eq_minpoly_rat hζ hn] at v
  obtain ⟨R,hR⟩ := v
  apply nz
  have a := hP 1
  rw [pow_one,one_smul,hR,map_mul,minpoly.aeval,zero_mul] at a
  exact a.symm

theorem descend (hx : Rational x) (hy : Rational y) {i : I} (nz : coeff x s i ≠ 0)
    (hn : 0 < N) (d : m ∣ N) (kill : m • s = 0) (odd : ¬2 ∣ N) {r : ℂ}
    (root : r^N = 1) (e : coeff y s i = r * coeff x s i) : r^m = 1 := by
  obtain ⟨k,hk,hu⟩ := choose_unit m N hn.ne' odd
  have fixs : (m*k+1) • s = s := by
    rw [succ_nsmul,mul_comm,mul_smul,kill,nsmul_zero,zero_add]
  have dn : N • s = 0 := by
    obtain ⟨a,rfl⟩ := d
    rw [mul_comm,mul_smul,kill,nsmul_zero]
  have eq := conjugate hx hy hn dn root e hu
  rw [fixs,e] at eq
  have a := mul_right_cancel₀ nz eq
  rw [pow_succ] at a
  have ne : r ≠ 0 := by intro z;rw [z,zero_pow hn.ne'] at root;exact zero_ne_one root
  have h : r^(m*k) = 1 := mul_right_cancel₀ ne (by rw [one_mul];exact a.symm)
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (hk.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr root)).symm.dvd_of_dvd_mul_right
    (orderOf_dvd_iff_pow_eq_one.mpr h)

assert_kernel_only descend
assert_kernel_only survives

end
end TetraStereo.Four.Law.Spectral.Binary
