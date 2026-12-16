import TetraStereo.Combinatorics.FourLawPBounds

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- When 3 is absent, every even target admits a move by two. At 2 itself
both summands are odd, and at each larger prime only three residues are excluded. -/
theorem slide_even (n j : ℕ) (hn : n ≠ 0) (ok : ¬3 ∣ n) :
    ∃ u v : ℕ, u.Coprime n ∧ v.Coprime n ∧ (u+2).Coprime n ∧ u+v ≡ 2*j [MOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,by simp,by simp,by simp,Nat.modEq_one⟩
  | prime_pow p k hp hk =>
    have dvd := dvd_pow_self p hk.ne'
    have h3 : p ≠ 3 := by rintro rfl;contradiction
    have hu : ∃ u : ℕ, 0 < u ∧ u < p ∧ ¬ p ∣ u+2 ∧ (2*j)%p ≠ u := by
      by_cases e : p = 2
      · subst p;exact ⟨1,by decide,by decide,by decide,by omega⟩
      have h4 : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
      have h5 : 5 ≤ p := by have := hp.two_le;omega
      by_cases e' : (2*j)%p = 1
      · exact ⟨2,by omega,by omega,fun f => by have := Nat.le_of_dvd (by omega) f;omega,by omega⟩
      exact ⟨1,by omega,by omega,fun f => by have := Nat.le_of_dvd (by omega) f;omega,e'⟩
    obtain ⟨u,hu,hlt,hd',hj⟩ := hu
    have bound := Nat.le_of_dvd (pow_pos hp.pos k) dvd
    let v := 2*j + p^k - u
    have eq : u+v = 2*j+p^k := by unfold v;omega
    have hv : ¬ p ∣ v := by
      intro h
      apply hj
      have a := congrArg (· % p) eq
      simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_zero_of_dvd dvd,
        Nat.mod_eq_of_lt hlt] using a.symm
    refine ⟨u,v,hp.coprime_pow_of_not_dvd (fun h => not_le.mpr hlt (Nat.le_of_dvd hu h)),
      hp.coprime_pow_of_not_dvd hv,hp.coprime_pow_of_not_dvd hd',?_⟩
    rw [eq];simp [Nat.ModEq]
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,v,hu,hv,hup,h⟩ := ia (by omega) (fun e => ok (dvd_mul_of_dvd_left e _))
    obtain ⟨w,z,hw,hz,hwp,g⟩ := ib (by omega) (fun e => ok (dvd_mul_of_dvd_right e _))
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co v z
    exact ⟨r,s,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,
      Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hv,sz.gcd_eq.trans hz⟩,
      Nat.coprime_mul_iff_right.mpr
        ⟨(ru.add_right 2).gcd_eq.trans hup,(rw'.add_right 2).gcd_eq.trans hwp⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨(ru.add sv).trans h,(rw'.add sz).trans g⟩⟩

variable {s : AddChar G ℂ}

theorem even_moves (hx : Rational x) (eq : Deck k x y) (hk : 4 ≤ k)
    (ok : ¬3 ∣ Fintype.card G) (i : I) (h : coeff x s i ≠ 0) (j : ℕ) :
    Wave x y 2 ((2*j) • s) (ratio x y s i ^ (2*j)) := by
  induction j with
  | zero => rw [Nat.mul_zero,zero_nsmul,pow_zero];exact Wave.identity
  | succ j ih =>
    rw [Nat.mul_succ]
    exact Wave.slide hx eq hk i h (Wave.twice i h) ih (slide_even _ _ Fintype.card_ne_zero ok)

theorem all_moves (hx : Rational x) (eq : Deck k x y) (hk : 4 ≤ k)
    (ok : ¬3 ∣ Fintype.card G) (i : I) (h : coeff x s i ≠ 0) (j : ℕ) :
    Wave x y 3 (j • s) (ratio x y s i ^ j) := by
  rcases Nat.even_or_odd j with ⟨u,e⟩ | ⟨u,e⟩
  · rw [e,← two_mul]; exact Probe.raise (even_moves hx eq hk ok i h u) (by decide)
  rw [e,pow_succ,succ_nsmul]
  exact (even_moves hx eq hk ok i h u).mul (Wave.base i h)

assert_kernel_only all_moves

end Spectral

end Law

end
end TetraStereo.Four
