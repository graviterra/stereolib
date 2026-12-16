import TetraStereo.Combinatorics.UniversalExchangeBandsMixed

/-! # When do arbitrarily many powers work on one ring shape? -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
open UniversalStereo Set

open Nat

variable {n : ℕ} [NeZero n] {D : Set (XYZ (Site n) → ℝ)}

/-- All requests have one starting shape. Each may use its own path. -/
def realizes (n : ℕ) (D : Set (XYZ (Site n) → ℝ)) (K : Set ℕ) :=
  ∃ x ∈ D, ∀ k ∈ K, Moves (marking n) D x (step n ^ k)

omit [NeZero n] in
/-- A criterion that survives additional geometric restrictions. Its second
hypothesis requires just one accessible power for each prime factor of n. -/
theorem gcd_test (blocked : ∀ x, ¬ Moves (marking n) D x (step n))
    (supply : ∀ p : ℕ, p.Prime → p ∣ n → ∃ x, Moves (marking n) D x (step n ^ p))
    (K : Set ℕ) :
    realizes n D K ↔ ¬ n.Coprime (setGcd K) := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨d,a,_⟩ := motion_period (marking n) hx (step n)
    have dn : d ∣ n := (a n).mp (by dsimp only; rw [full_turn]; exact Moves.one _ hx)
    have ne : d ≠ 1 := by
      rintro rfl
      have r : Moves (marking n) D x ((step n)^1) := (a 1).mpr dvd_rfl
      rw [pow_one] at r
      exact blocked x r
    obtain ⟨p,pr,b⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨p,pr,b.trans dn,dvd_setGcd_iff.mpr (fun k hk => b.trans ((a k).mp (h k hk)))⟩
  rintro ⟨p,pr,pn,pc⟩
  obtain ⟨x,h⟩ := supply p pr pn
  refine ⟨x,h.2.source_mem,fun k hk => ?_⟩
  obtain ⟨j,rfl⟩ := dvd_setGcd_iff.mp pc k hk
  rw [pow_mul]
  exact (dynamic _ _ _ h.2.source_mem).pow_mem h _

theorem mixed_gcd (K : Set ℕ) : realizes n (mixed n) K ↔ ¬ n.Coprime (setGcd K) :=
  gcd_test period_one_impossible
    (fun _ hp pn => ⟨_,mixed_multiple hp pn dvd_rfl⟩) K

theorem singleton_iff (n : ℕ) (E : Set (XYZ (Site n) → ℝ)) (k : ℕ) :
    realizes n E {k} ↔ k ∈ possible (marking n) E (step n) :=
  ⟨fun ⟨x,_,h⟩ => ⟨x,h k rfl⟩,fun ⟨x,h⟩ =>
    ⟨x,h.2.source_mem,fun _ e => (show _ = k from e).symm ▸ h⟩⟩

theorem single_gcd (k : ℕ) :
    k ∈ possible (marking n) (mixed n) (step n) ↔ ¬ n.Coprime k := by
  have e : setGcd {k} = k :=
    Nat.dvd_antisymm (setGcd_dvd_of_mem rfl) (dvd_setGcd_iff.mpr fun _ h => by
      rw [show _ = k from h])
  rw [← singleton_iff,mixed_gcd,e]

/-- A ring with at least two distinct prime divisors fools every separate
prime test at every exponent. Exactly the coprime exponents are spurious. -/
theorem false_positives {p q : ℕ} (pr : p.Prime) (qr : q.Prime)
    (pn : p ∣ n) (qn : q ∣ n) (ne : p ≠ q) (k : ℕ) :
    let s := possible (marking n) (mixed n) (step n)
    LocalPass s k ∧ (k ∉ s ↔ n.Coprime k) := by
  have hit (a : ℕ) (ha : a.Prime) (b : a ∣ n) :
      k * a ∈ possible (marking n) (mixed n) (step n) :=
    ⟨_,mixed_multiple ha b (dvd_mul_left _ _)⟩
  refine ⟨fun r hr => ?_,by simp only [single_gcd,not_not]⟩
  by_cases h : r = p
  · subst r
    exact ⟨q,mt (prime_dvd_prime_iff_eq pr qr).mp ne,hit _ qr qn⟩
  exact ⟨p,mt (prime_dvd_prime_iff_eq hr pr).mp h,hit _ pr pn⟩

assert_kernel_only gcd_test
assert_kernel_only mixed_gcd
assert_kernel_only singleton_iff
assert_kernel_only single_gcd
assert_kernel_only false_positives
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
