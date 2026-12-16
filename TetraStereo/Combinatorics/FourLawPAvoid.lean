import TetraStereo.Combinatorics.FourLawPOrient

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

/-- A unit pair summing to j, where the first unit can take the next
step without leaving the unit group. At 3 there is just one obstruction. -/
theorem slide_pair (n j δ : ℕ) (odd : Odd n) (hd : δ = 1 ∨ δ = 2)
    (ok : (δ = 1 ∧ j%3 ≠ 1) ∨ (δ = 2 ∧ j%3 ≠ 2)) :
    ∃ u v : ℕ, u.Coprime n ∧ v.Coprime n ∧ (u+δ).Coprime n ∧ u+v ≡ j [MOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at odd
  | one => exact ⟨1,1,by simp,by simp,by simp,Nat.modEq_one⟩
  | prime_pow p k hp hk =>
    have op := (Nat.odd_pow_iff hk.ne').mp odd
    have h3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t,ht⟩ := op;omega
    have hu : ∃ u : ℕ, 0 < u ∧ u < p ∧ ¬ p ∣ u+δ ∧ j%p ≠ u := by
      by_cases h : p = 3
      · subst p
        rcases ok with ⟨rfl,he⟩|⟨rfl,he⟩
        · exact ⟨1,by decide,by decide,by decide,he⟩
        exact ⟨2,by decide,by decide,by decide,he⟩
      have h5 : 5 ≤ p := by obtain ⟨t,ht⟩ := op;omega
      by_cases e : j%p = 1
      · exact ⟨2,by omega,by omega,fun f => by have := Nat.le_of_dvd (by omega) f;omega,by omega⟩
      exact ⟨1,by omega,by omega,fun f => by have := Nat.le_of_dvd (by omega) f;omega,e⟩
    obtain ⟨u,hu,hlt,hd',hj⟩ := hu
    have dvd := dvd_pow_self p hk.ne'
    have bound := Nat.le_of_dvd (pow_pos hp.pos k) dvd
    let v := j + p^k - u
    have eq : u+v = j+p^k := by unfold v;omega
    have hv : ¬ p ∣ v := by
      intro h
      apply hj
      have a := congrArg (· % p) eq
      simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_zero_of_dvd dvd,
        Nat.mod_eq_of_lt hlt] using a.symm
    refine ⟨u,v,hp.coprime_pow_of_not_dvd (fun h => not_le.mpr hlt (Nat.le_of_dvd hu h)),
      hp.coprime_pow_of_not_dvd hv,hp.coprime_pow_of_not_dvd hd',?_⟩
    rw [eq];simp [Nat.ModEq]
  | coprime a b _ _ co ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    obtain ⟨u,v,hu,hv,hup,h⟩ := ia oa
    obtain ⟨w,z,hw,hz,hwp,g⟩ := ib ob
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co v z
    exact ⟨r,s,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,
      Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hv,sz.gcd_eq.trans hz⟩,
      Nat.coprime_mul_iff_right.mpr
        ⟨(ru.add_right δ).gcd_eq.trans hup,(rw'.add_right δ).gcd_eq.trans hwp⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨(ru.add sv).trans h,(rw'.add sz).trans g⟩⟩

assert_kernel_only slide_pair

end Spectral

end Law

end
end TetraStereo.Four
