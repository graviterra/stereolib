import TetraStereo.Combinatorics.FourLawPAnti

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

/-- The sharp translation order for rational channel arrays on an
even cyclic group of order N ≥ 4. -/
def stageOrder (N : ℕ) :=
  if 3 ∣ N ∨ 3 ≤ N.primeFactors.card then 6
  else if 4 ∣ N ∧ 2 ≤ N.primeFactors.card then 5 else 4

inductive Shape (N : ℕ) : ℕ → Prop
  | six (d : 6 ∣ N) : Shape N 6
  | two (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (r3 : 3 ≤ r) (s3 : 3 ≤ s)
      (ne : r ≠ s) (d : 2*r*s ∣ N) : Shape N 6
  | mixed (a b q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
      (sz : N = 2^a*q^b) (d : 4*q ∣ N) : Shape N 5
  | twice (b q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (sz : N = 2*q^b) : Shape N 4
  | power (a : ℕ) (sz : N = 2^a) : Shape N 4

theorem stage_shape (N : ℕ) (hN : 4 ≤ N) (even : Even N) : Shape N (stageOrder N) := by
  have two := even.two_dvd
  by_cases h3 : 3 ∣ N
  · rw [stageOrder,if_pos (.inl h3)]
    exact .six ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd two h3)
  obtain ⟨a,m,hm,size⟩ := Nat.exists_eq_two_pow_mul_odd (show N ≠ 0 by omega)
  have nm : ¬2 ∣ m := by obtain ⟨j,hj⟩ := hm;omega
  have mp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;simp at nm)
  obtain ⟨a,rfl⟩ : ∃ b, a = b+1 := by
    cases a with
    | zero => simp at size;omega
    | succ a => exact ⟨a,rfl⟩
  have count : N.primeFactors.card = m.primeFactors.card + 1 := by
    have nmem : 2 ∉ m.primeFactors := fun h => nm (Nat.mem_primeFactors.mp h).2.1
    rw [size,Nat.primeFactors_mul (by positivity) mp.ne',Nat.primeFactors_pow_succ,
      Nat.prime_two.primeFactors,singleton_union,card_insert_of_notMem nmem]
  by_cases one : m = 1
  · rw [one] at count size
    simp only [Nat.primeFactors_one,card_empty] at count
    rw [stageOrder,if_neg (by omega),if_neg (by omega)]
    exact .power _ (by rwa [mul_one] at size)
  have small (q : ℕ) (h : q ∈ m.primeFactors) : 3 ≤ q := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    have : q ≠ 2 := by rintro rfl;contradiction
    have := pr.two_le
    omega
  have twice : 2*m ∣ N := by
    rw [size]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero a)) dvd_rfl
  by_cases pow : IsPrimePow m
  · have c := isPrimePow_iff_card_primeFactors_eq_one.mp pow
    obtain ⟨q,b,hq,hb,hpow⟩ := (isPrimePow_nat_iff m).mp pow
    have d : q ∣ m := by rw [← hpow];exact dvd_pow_self _ hb.ne'
    have q3 := small q (Nat.mem_primeFactors.mpr ⟨hq,d,mp.ne'⟩)
    have q5 : 5 ≤ q := by
      have nq : q ≠ 3 := fun h => h3 (h ▸ (d.trans (dvd_of_mul_left_dvd twice)))
      have n4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hq
      omega
    rw [stageOrder,if_neg (by omega)]
    by_cases h4 : 4 ∣ N
    · rw [if_pos (by omega)]
      have co := (Nat.prime_two.coprime_iff_not_dvd.mpr
        (show ¬2 ∣ q from fun u => nm (u.trans d))).pow_left 2
      exact .mixed (a+1) b q hq q5 (by rwa [hpow])
        (co.mul_dvd_of_dvd_of_dvd h4 (d.trans (dvd_of_mul_left_dvd twice)))
    rw [if_neg (by omega)]
    have az : a = 0 := by
      by_contra h
      apply h4
      rw [size]
      exact dvd_mul_of_dvd_left (show 2^2 ∣ 2^(a+1) from pow_dvd_pow _ (by omega)) _
    exact .twice b q hq q5 (by rw [hpow,size,az,pow_one])
  have nt := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ m)).mp pow
  have big := one_lt_card_iff_nontrivial.mpr nt
  rw [stageOrder,if_pos (by omega)]
  obtain ⟨r,hr,s,hs,ne⟩ := nt
  have pr := Nat.mem_primeFactors.mp hr
  have ps := Nat.mem_primeFactors.mp hs
  apply Shape.two r s pr.1 ps.1 (small _ hr) (small _ hs) ne
  rw [mul_assoc]
  exact (Nat.mul_dvd_mul_left 2 (((Nat.coprime_primes pr.1 ps.1).mpr ne).mul_dvd_of_dvd_of_dvd
    pr.2.1 ps.2.1)).trans twice

assert_kernel_only stage_shape

end Spectral

end Law

end
end TetraStereo.Four
