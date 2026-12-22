import TetraStereo.Combinatorics.FourLawRUCancelAlign

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}


/-- Normalize a frequency locally to zero or minus one at each prime.
The normalizing factor is a unit globally. -/
theorem normalize_mode (m v : ℕ) (hm : m ≠ 0) :
    ∃ d : ℕ, d.Coprime m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∣ v ∨ p ∣ v*d+1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,by simp,fun p hp h => (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim⟩
  | prime_pow p k hp hk =>
    by_cases h : p ∣ v
    · refine ⟨1,by simp,fun q hq hq' => Or.inl ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')]
    letI : NeZero p := ⟨hp.ne_zero⟩
    let d := (-(v : ZMod p)⁻¹).val
    have eq : p ∣ v*d+1 := by
      rw [← Nat.modEq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff]
      simp [d,ZMod.coe_mul_inv_eq_one _ (hp.coprime_iff_not_dvd.mpr h).symm]
    refine ⟨d,hp.coprime_pow_of_not_dvd ?_,fun q hq hq' => Or.inr ?_⟩
    · intro bad
      exact hp.ne_one (Nat.eq_one_of_dvd_one
        ((Nat.dvd_add_right (dvd_mul_of_dvd_right bad v)).mp eq))
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')]
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,hu,h⟩ := ia (by omega)
    obtain ⟨w,hw,k⟩ := ib (by omega)
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    refine ⟨r,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,?_⟩
    intro p hp hd
    rcases hp.dvd_mul.mp hd with da|db
    · exact (h p hp da).imp_right fun e => Nat.modEq_zero_iff_dvd.mp
        ((((ru.of_dvd da).mul_left v).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr e))
    exact (k p hp db).imp_right fun e => Nat.modEq_zero_iff_dvd.mp
      ((((rw'.of_dvd db).mul_left v).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr e))

variable {v d : ℕ}

theorem minus_unit (hm : m ≠ 0)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ v ∨ p ∣ v*d+1)
    (c : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ v → ¬p ∣ c)
    (k : ∀ p : ℕ, p.Prime → ¬p ∣ v → ¬p ∣ c+1) :
    ∃ a : ℕ, a.Coprime m ∧ a+v*d ≡ c [MOD m] := by
  letI : NeZero m := ⟨hm⟩
  let a := ((c : ZMod m) - (v*d : ℕ)).val
  have eq : a + v*d ≡ c [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [a]
  refine ⟨a,Nat.coprime_of_dvd (fun p hp ha hd => ?_),eq⟩
  have e : v*d ≡ c [MOD p] := by
    have u := (Nat.modEq_zero_iff_dvd.mpr ha).add_right (v*d)
    rw [zero_add] at u
    exact u.symm.trans (eq.of_dvd hd)
  by_cases hv : p ∣ v
  · exact h p hp hv (Nat.modEq_zero_iff_dvd.mp
      (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hv d))))
  exact k p hp hv (Nat.modEq_zero_iff_dvd.mp
    ((e.symm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr ((good p hp hd).resolve_left hv))))

theorem plus_unit (good : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ v ∨ p ∣ v*d+1)
    (c : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ v → ¬p ∣ c)
    (k : ∀ p : ℕ, p.Prime → ¬p ∣ v → ¬p ∣ c-1) :
    (c+v*d).Coprime m := by
  refine Nat.coprime_of_dvd (fun p hp ha hd => ?_)
  by_cases hv : p ∣ v
  · exact h p hp hv ((Nat.dvd_add_left (dvd_mul_of_dvd_left hv d)).mp ha)
  have e := Nat.dvd_sub ha ((good p hp hd).resolve_left hv)
  rw [show c+v*d-(v*d+1)=c-1 by omega] at e
  exact k p hp hv e

assert_kernel_only normalize_mode
assert_kernel_only minus_unit
assert_kernel_only plus_unit

end
end TetraStereo.Four.Law.Spectral.Binary
