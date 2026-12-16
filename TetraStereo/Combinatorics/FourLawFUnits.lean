import TetraStereo.Combinatorics.FourLawFRational

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

theorem two_units (n j : ℕ) (hn : n ≠ 0) :
    ∃ u v : ℕ, u.Coprime n ∧ v.Coprime n ∧ u + v ≡ 2*j [MOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,by simp,by simp,Nat.modEq_one⟩
  | prime_pow p k hp hk =>
    by_cases h : p ∣ j
    · have h1 : ¬ p ∣ 2*j+1 := by
        intro he
        exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)).mp he))
      have e : 1 ≤ p^k := Nat.one_le_iff_ne_zero.mpr hn
      refine ⟨2*j+1,p^k-1,hp.coprime_pow_of_not_dvd h1,
        ((Nat.coprime_self_sub_right e).mpr (by simp)).symm,?_⟩
      rw [show 2*j+1+(p^k-1) = 2*j+p^k by omega]
      simp [Nat.ModEq]
    exact ⟨j,j,hp.coprime_pow_of_not_dvd h,hp.coprime_pow_of_not_dvd h,by rw [two_mul]⟩
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,v,hu,hv,h⟩ := ia (by omega)
    obtain ⟨w,z,hw,hz,k⟩ := ib (by omega)
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co v z
    exact ⟨r,s,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,
      Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hv,sz.gcd_eq.trans hz⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(ru.add sv).trans h,(rw'.add sz).trans k⟩⟩

theorem Rational.neg (h : Rational x) (s : AddChar G ℂ) (i : I)
    (nz : coeff x s i ≠ 0) : coeff x (-s) i ≠ 0 := by
  have e : (Fintype.card G-1) • s = -s := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul,Nat.sub_add_cancel Fintype.card_pos]
    ext a
    rw [AddChar.nsmul_apply,← s.map_nsmul_eq_pow,card_nsmul_eq_zero]
    simp
  rw [← e]
  exact h.unit s i ((Nat.coprime_self_sub_right Fintype.card_pos).mpr (by simp)).symm nz

theorem Rational.even (h : Rational x) (s : AddChar G ℂ) (i : I)
    (nz : coeff x s i ≠ 0) (j : ℕ) :
    ∃ L : List (AddChar G ℂ × I), L.length = 2 ∧ modes L = (2*j) • s ∧ spectrum x L ≠ 0 := by
  obtain ⟨u,v,hu,hv,hm⟩ := two_units (Fintype.card G) j Fintype.card_ne_zero
  refine ⟨[(u • s,i),(v • s,i)],rfl,?_,?_⟩
  · simp only [modes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_smul]
    ext a
    simp only [AddChar.nsmul_apply,← s.map_nsmul_eq_pow]
    exact congrArg s (nsmul_eq_nsmul_iff_modEq.mpr (hm.of_dvd addOrderOf_dvd_card))
  simpa [spectrum] using mul_ne_zero (h.unit s i hu nz) (h.unit s i hv nz)

assert_kernel_only Rational.even

end Spectral

end Law

end
end TetraStereo.Four
