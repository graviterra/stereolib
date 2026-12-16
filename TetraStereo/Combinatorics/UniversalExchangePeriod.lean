import TetraStereo.Combinatorics.UniversalExchangeAction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas

/-! # One divisibility criterion for rational integrality and feasible powers -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange
open Nat

/-- Testing at p permits multiplying by any integer prime to p. -/
def AtPrime (R : ℕ → Prop) (p : ℕ) := ∃ k, ¬ p ∣ k ∧ R k

/-- The nonnegative part of the subgroup of returning exponents.
The index zero describes an infinite orbit with no positive return. -/
def Period (R : ℕ → Prop) (d : ℕ) := ∀ k, R k ↔ d ∣ k

variable {R : ℕ → Prop} {d n p : ℕ}

theorem Period.test (a : Period R d) (p : ℕ) : AtPrime R p ↔ ¬ p ∣ d := by
  constructor
  · rintro ⟨k,h,r⟩ z
    exact h (z.trans ((a k).mp r))
  exact fun h => ⟨d,h,(a d).mpr dvd_rfl⟩

theorem Period.all (a : Period R d) : R 1 ↔ ∀ p : ℕ, p.Prime → AtPrime R p := by
  constructor
  · exact fun h p hp => ⟨1,hp.not_dvd_one,h⟩
  intro h
  by_cases e : d = 1
  · exact (a 1).mpr (e ▸ dvd_refl d)
  obtain ⟨q,hq,b⟩ := Nat.exists_prime_and_dvd e
  exact ((a.test q).mp (h q hq) b).elim

theorem Period.primary (a : Period R d) (hn : n ≠ 0) (r : R n) (hp : p.Prime) :
    AtPrime R p ↔ R (ordCompl[p] n) := by
  refine ⟨fun h => (a _).mpr (dvd_ordCompl_of_dvd_not_dvd ((a n).mp r) ((a.test p).mp h)),?_⟩
  exact fun h => ⟨_,not_dvd_ordCompl hp hn,h⟩

theorem Period.finite (a : Period R d) (hn : n ≠ 0) (r : R n) :
    R 1 ↔ ∀ p ∈ n.primeFactors, R (ordCompl[p] n) := by
  rw [a.all]
  constructor
  · intro h p hp
    have b := prime_of_mem_primeFactors hp
    exact (a.primary hn r b).mp (h p b)
  intro h p hp
  by_cases b : p ∣ n
  · exact (a.primary hn r hp).mpr (h p (mem_primeFactors.mpr ⟨hp,b,hn⟩))
  exact ⟨n,b,r⟩

/-- No commutativity of the ambient group or normality of H is required. -/
theorem subgroup_period {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    ∃! d, Period (fun k : ℕ => g ^ k ∈ H) d := by
  classical
  suffices ∃ d, Period (fun k : ℕ => g ^ k ∈ H) d by
    obtain ⟨d,a⟩ := this
    exact ⟨d,a,fun e b => Nat.dvd_antisymm ((b d).mp ((a d).mpr dvd_rfl))
      ((a e).mp ((b e).mpr dvd_rfl))⟩
  by_cases r : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ H
  · let d := Nat.find r
    have hd : 0 < d := (Nat.find_spec r).1
    have h : g ^ d ∈ H := (Nat.find_spec r).2
    refine ⟨d,fun k => ⟨fun a => ?_,?_⟩⟩
    · have b := H.mul_mem (H.inv_mem (H.pow_mem h (k/d))) a
      rw [← pow_mul,show g ^ k = g ^ (d * (k/d)) * g ^ (k%d) by
        rw [← pow_add,Nat.div_add_mod],inv_mul_cancel_left] at b
      apply Nat.dvd_of_mod_eq_zero
      by_contra ne
      exact (Nat.mod_lt k hd).not_ge (Nat.find_min' r ⟨Nat.pos_of_ne_zero ne,b⟩)
    rintro ⟨j,rfl⟩
    rw [pow_mul]
    exact H.pow_mem h _
  refine ⟨0,fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k => exact iff_of_false (fun h => r ⟨_,Nat.succ_pos _,h⟩) (by simp)

/-- A rational passes at p precisely when its reduced denominator is a p-unit. -/
def IntegralMultiple (q : ℚ) (k : ℕ) := ∃ z : ℤ, (k : ℚ) * q = z

theorem rational_period (q : ℚ) : Period (IntegralMultiple q) q.den := by
  intro k
  constructor
  · rintro ⟨z,h⟩
    by_cases e : k = 0
    · simp [e]
    have r : q = Rat.divInt z (k : ℤ) := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by exact_mod_cast e),mul_comm,h]
    have b := Rat.den_dvd z k
    rw [← r] at b
    exact_mod_cast b
  rintro ⟨j,rfl⟩
  refine ⟨j * q.num,?_⟩
  rw [Nat.cast_mul,mul_comm (q.den : ℚ),mul_assoc,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]

theorem integral_iff (q : ℚ) :
    (∃ z : ℤ, q = z) ↔ ∀ p : ℕ, p.Prime → ¬ p ∣ q.den := by
  simpa only [IntegralMultiple,Nat.cast_one,one_mul,(rational_period q).test] using
    (rational_period q).all

variable {I : Type} {m : Marking I} {D : Set (XYZ I → ℝ)} {x : XYZ I → ℝ}

theorem motion_period (m : Marking I) (hx : x ∈ D) (g : Op I) :
    ∃! d, Period (fun k : ℕ => Moves m D x (g ^ k)) d :=
  subgroup_period (dynamic m D x hx) g

theorem moves_local (m : Marking I) (hx : x ∈ D) (g : Op I) :
    Moves m D x g ↔ ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ∧ Moves m D x (g ^ k) := by
  obtain ⟨d,a,_⟩ := motion_period m hx g
  simpa only [pow_one,AtPrime] using a.all

theorem moves_primary (m : Marking I) (hx : x ∈ D) (g : Op I) (hn : n ≠ 0) (e : g ^ n = 1) :
    Moves m D x g ↔ ∀ p ∈ n.primeFactors, Moves m D x (g ^ ordCompl[p] n) := by
  obtain ⟨d,a,_⟩ := motion_period m hx g
  have r : Moves m D x (g ^ n) := e.symm ▸ Moves.one m hx
  simpa only [pow_one] using a.finite hn r

assert_kernel_only Period.test
assert_kernel_only Period.all
assert_kernel_only Period.primary
assert_kernel_only Period.finite
assert_kernel_only subgroup_period
assert_kernel_only rational_period
assert_kernel_only integral_iff
assert_kernel_only motion_period
assert_kernel_only moves_local
assert_kernel_only moves_primary
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange
