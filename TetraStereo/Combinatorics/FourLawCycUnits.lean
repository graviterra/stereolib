import TetraStereo.Combinatorics.FourLawCycGalois

/-! After removing one character, unit phases take two reciprocal values. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {n : ℕ} {i : I}

private theorem unit_cases {u : ℕ} (d : 6 ∣ n) (hu : u.Coprime n) :
    u % 6 = 1 ∨ u % 6 = 5 := by
  have nd : ¬ 2 ∣ u := Nat.prime_two.coprime_iff_not_dvd.mp
    (hu.of_dvd_right (dvd_trans (by decide : 2 ∣ 6) d)).symm
  have nt : ¬ 3 ∣ u := Nat.prime_three.coprime_iff_not_dvd.mp
    (hu.of_dvd_right (dvd_trans (by decide : 3 ∣ 6) d)).symm
  omega

private theorem opposite {u : ℕ} (hn : 0 < n) (d : 6 ∣ n)
    (hu : u.Coprime n) (r : u % 6 = 5) :
    ∃ v : ℕ, v.Coprime n ∧ v % 6 = 1 ∧ u+v ≡ 0 [MOD n] := by
  let v := n-u%n
  have lt := Nat.mod_lt u hn
  have eu : u%n ≡ u [MOD n] := by simp [Nat.ModEq]
  have c : (u%n).Coprime n := eu.gcd_eq.trans hu
  have cv : v.Coprime n := ((Nat.coprime_self_sub_right lt.le).mpr c.symm).symm
  have e : u+v ≡ 0 [MOD n] := (eu.symm.add_right v).trans (by
    rw [show u%n+v = n by unfold v; omega]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have six := Nat.modEq_zero_iff_dvd.mp (e.of_dvd d)
  exact ⟨v,cv,by omega,e⟩

/-- The exponent e clears one negative power. It is 2 at residue 1 and
0 at residue -1. -/
theorem unit_values (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    (hn : 0 < n) (d : 6 ∣ n) (kill : n • s = 0)
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) i ≠ 0) :
    ∃ c z : ℂ, c^n = 1 ∧ z ≠ 0 ∧ ratio x y s i = z*c ∧
      ∀ u : ℕ, u.Coprime n → ∃ e : ℕ, (e = 0 ∨ e = 2) ∧ (u+1)%6 = e ∧
        z * ratio x y (u • s) i = z^e * c^u := by
  obtain ⟨c,hc,pc⟩ := unit_phase (fourier_phases hx hy eq hn kill ns n2) hn
  have ne : c ≠ 0 := by intro bad; rw [bad,zero_pow hn.ne'] at hc; exact zero_ne_one hc
  let z := ratio x y s i / c
  have hz : z ≠ 0 := div_ne_zero (ratio_live hx eq ns) ne
  have base : ratio x y s i = z*c := (div_mul_cancel₀ _ ne).symm
  have pos (u : ℕ) (hu : u.Coprime n) (r : u%6 = 1) :
      ratio x y (u • s) i = z*c^u := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, u = 1+6*j := ⟨u/6,by omega⟩
    subst u
    have e := pc j hu
    rw [one_smul,base] at e
    rw [e,pow_add,pow_one]
    ring
  refine ⟨c,z,hc,hz,base,fun u hu => ?_⟩
  rcases unit_cases d hu with h|h
  · exact ⟨2,.inr rfl,by omega,by rw [pos u hu h]; ring⟩
  obtain ⟨v,hv,r,m⟩ := opposite hn d hu h
  have w := (Wave.base (y := y) i (survives hx hn kill ns hu)).mul
    (Wave.base i (survives hx hn kill ns hv))
  rw [← add_smul,nsmul_eq_nsmul_iff_modEq.mpr
    (m.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)),zero_nsmul] at w
  have zero := w.closed eq (by decide)
  rw [pos v hv r] at zero
  refine ⟨0,.inl rfl,by omega,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero v ne)
  rw [pow_zero,one_mul,← pow_add,power hc m,pow_zero,← zero]
  ring

assert_kernel_only unit_values

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
