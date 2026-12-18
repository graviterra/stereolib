import TetraStereo.Combinatorics.FourLawWResults

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

theorem odd_shift (n j : ℕ) (hn : n ≠ 0) (hj : Odd j) :
    ∃ v : ℕ, v.Coprime n ∧ (j + 2*v).Coprime n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,by simp⟩
  | prime_pow q k hq hk =>
    by_cases e : q ∣ j+2
    · have ne : ¬ q ∣ 2 := by
        intro d
        have h := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d
        subst q
        obtain ⟨i,hi⟩ := hj
        omega
      exact ⟨2,hq.coprime_pow_of_not_dvd ne,hq.coprime_pow_of_not_dvd
        (fun h => ne (by simpa using Nat.dvd_sub h e))⟩
    exact ⟨1,by simp,hq.coprime_pow_of_not_dvd (by simpa using e)⟩
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,hu,fu⟩ := ia (by omega)
    obtain ⟨v,hv,fv⟩ := ib (by omega)
    obtain ⟨w,wu,wv⟩ := Nat.chineseRemainder co u v
    exact ⟨w,Nat.coprime_mul_iff_right.mpr ⟨wu.gcd_eq.trans hu,wv.gcd_eq.trans hv⟩,
      Nat.coprime_mul_iff_right.mpr ⟨((wu.mul_left 2).add_left j).gcd_eq.trans fu,
        ((wv.mul_left 2).add_left j).gcd_eq.trans fv⟩⟩

/-- Two full-order frequencies give every even exponent. A full-order
frequency and twice another give every odd exponent. -/
theorem split_index (hn : n ≠ 0) (j : ℕ) :
    ∃ u v : ℕ, u.Coprime n ∧ v.Coprime n ∧
      (u+v ≡ j [MOD n] ∨ u+2*v ≡ j [MOD n]) := by
  rcases Nat.even_or_odd j with ⟨i,e⟩|h
  · obtain ⟨u,v,hu,hv,g⟩ := two_units n i hn
    rw [e,← two_mul]
    exact ⟨u,v,hu,hv,Or.inl g⟩
  obtain ⟨v,hv,u⟩ := odd_shift n j hn h
  let w := n-v%n
  have l : v%n < n := Nat.mod_lt _ (by omega)
  have cw : w.Coprime n := (Nat.coprime_self_sub_left l.le).mpr
    ((Nat.mod_modEq v n).gcd_eq.trans hv)
  refine ⟨_,w,u,cw,Or.inr ?_⟩
  have e : v+w ≡ 0 [MOD n] := by
    have eq : v%n+w = n := by unfold w; omega
    exact ((Nat.mod_modEq v n).symm.add_right w).trans (by rw [eq];simp [Nat.ModEq])
  rw [add_assoc,← mul_add]
  simpa using (e.mul_left 2).add_left j

assert_kernel_only split_index

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
