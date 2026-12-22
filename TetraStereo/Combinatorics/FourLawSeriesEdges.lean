import TetraStereo.Combinatorics.FourLawSeriesMoments

namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

def middle (f : PowerSeries K) (n q b : ℕ) : K :=
  ∑ i ∈ range (n+1) with b ≤ i ∧ b ≤ n-i, coeff i f * coeff (n-i) f * (-1:K)^i * i.choose q

theorem middle_eq (f : PowerSeries K) (n q b : ℕ) (hb : b+b < n) :
    middle f n q b =
    coeff b f * coeff (n-b) f * ((-1:K)^b * b.choose q + (-1:K)^(n-b)*(n-b).choose q) +
      middle f n q (b+1) := by
  unfold middle
  rw [show ((range (n+1)).filter (fun i => b ≤ i ∧ b ≤ n-i)) =
      insert b (insert (n-b) ((range (n+1)).filter (fun i => b+1 ≤ i ∧ b+1 ≤ n-i))) by
        ext i
        simp only [mem_filter,mem_range,mem_insert]
        omega,
    sum_insert (by simp; omega),sum_insert (by simp; omega),Nat.sub_sub_self (by omega : b ≤ n)]
  ring

theorem middle_zero {f : PowerSeries K} {n b : ℕ} (q : ℕ)
    (hz : ∀ i j, i+j=n → b ≤ i → b ≤ j → coeff i f ≠ 0 → coeff j f ≠ 0 → False) :
    middle f n q b = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [mem_filter,mem_range] at hi
  by_cases t : coeff i f = 0
  · rw [t,zero_mul,zero_mul,zero_mul]
  have z : coeff (n-i) f = 0 := by
    by_contra e
    exact hz i _ (by omega) hi.2.1 hi.2.2 t e
  rw [z,mul_zero,zero_mul,zero_mul]

theorem middle_single {f : PowerSeries K} {n b r : ℕ} (q : ℕ) (sum : r+r=n) (le : b ≤ r)
    (hz : ∀ i j, i+j=n → b ≤ i → b ≤ j → coeff i f ≠ 0 → coeff j f ≠ 0 → i=r) :
    middle f n q b = coeff r f ^ 2 * (-1:K)^r * r.choose q := by
  unfold middle
  rw [sum_eq_single_of_mem r (by rw [mem_filter,mem_range]; omega)]
  · rw [show n-r=r by omega, pow_two]
  intro i hi ne
  rw [mem_filter,mem_range] at hi
  by_cases t : coeff i f = 0
  · rw [t,zero_mul,zero_mul,zero_mul]
  have z : coeff (n-i) f = 0 := by
    by_contra e
    exact ne (hz i _ (by omega) hi.2.1 hi.2.2 t e)
  rw [z,mul_zero,zero_mul,zero_mul]

theorem middle_double {f : PowerSeries K} {n b r d : ℕ} (q : ℕ) (sum : r+d=n)
    (ne : r ≠ d) (br : b ≤ r) (bd : b ≤ d)
    (hz : ∀ i j, i+j=n → b ≤ i → b ≤ j → coeff i f ≠ 0 → coeff j f ≠ 0 → i=r ∨ i=d) :
    middle f n q b =
    coeff r f * coeff d f * ((-1:K)^r * r.choose q + (-1:K)^d*d.choose q) := by
  unfold middle
  have sub : {r,d} ⊆ ((range (n+1)).filter (fun i => b ≤ i ∧ b ≤ n-i)) := by
    intro i
    simp only [mem_insert,mem_singleton,mem_filter,mem_range]
    omega
  rw [← sum_subset sub]
  · rw [sum_pair ne,show n-r=d by omega,show n-d=r by omega]; ring
  intro i hi nmem
  rw [mem_filter,mem_range] at hi
  by_cases t : coeff i f = 0
  · rw [t,zero_mul,zero_mul,zero_mul]
  have z : coeff (n-i) f = 0 := by
    by_contra e
    apply nmem
    rw [mem_insert,mem_singleton]
    exact hz i _ (by omega) hi.2.1 hi.2.2 t e
  rw [z,mul_zero,zero_mul,zero_mul]

theorem edge {f : PowerSeries K} (u : coeff 0 f = 1) {n : ℕ} (pos : 0 < n) (q : ℕ) :
    core f n q =
    coeff n f * ((0 : ℕ).choose q + (-1:K)^n * n.choose q) + middle f n q 1 := by
  simpa only [middle,Nat.zero_le,true_and,filter_true,u,one_mul,pow_zero,Nat.sub_zero,
    core] using middle_eq f n q 0 pos

theorem odd_sign {n : ℕ} (h : n%2 = 1) : (-1:K)^n = -1 := by
  exact (Nat.odd_iff.mpr h).neg_one_pow

theorem even_sign {n : ℕ} (h : n%2 = 0) : (-1:K)^n = 1 := by
  exact (Nat.even_iff.mpr h).neg_one_pow

theorem edge_odd {f : PowerSeries K} (u : coeff 0 f = 1) {n : ℕ} (hn : n%2=1) :
    core f n 1 = - coeff n f * n + middle f n 1 1 := by
  rw [edge u (by omega),odd_sign hn]
  simp

theorem edge_even {f : PowerSeries K} (u : coeff 0 f = 1) {n : ℕ} (pos : 0 < n)
    (hn : n%2=0) : core f n 0 = 2 * coeff n f + middle f n 0 1 := by
  rw [edge u pos,even_sign hn,Nat.choose_zero_right,Nat.choose_zero_right]
  push_cast
  ring

theorem bin2 {n : ℕ} (lo : 1 ≤ n) : (n.choose 2 : K) * 2 = n * ((n:K)-1) := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq n 1)
  simpa [Nat.cast_sub lo] using h

theorem bin3 {n : ℕ} (lo : 2 ≤ n) :
    (n.choose 3 : K) * 6 = n * ((n:K)-1) * ((n:K)-2) := by
  have h : (n.choose 3 : K) * 3 = n.choose 2 * ((n:K)-2) := by
    simpa [Nat.cast_sub lo] using congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq n 2)
  linear_combination 2*h + ((n:K)-2)*bin2 (K:=K) (n:=n) (by omega)

theorem bin4 {n : ℕ} (lo : 3 ≤ n) :
    (n.choose 4 : K) * 24 = n * ((n:K)-1) * ((n:K)-2) * ((n:K)-3) := by
  have h : (n.choose 4 : K) * 4 = n.choose 3 * ((n:K)-3) := by
    simpa [Nat.cast_sub lo] using congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq n 3)
  linear_combination 6*h + ((n:K)-3)*bin3 (K:=K) (n:=n) (by omega)

theorem bin5 {n : ℕ} (lo : 4 ≤ n) :
    (n.choose 5 : K) * 120 = n * ((n:K)-1) * ((n:K)-2) * ((n:K)-3) * ((n:K)-4) := by
  have h : (n.choose 5 : K) * 5 = n.choose 4 * ((n:K)-4) := by
    simpa [Nat.cast_sub lo] using congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq n 4)
  linear_combination 24*h + ((n:K)-4)*bin4 (K:=K) (n:=n) (by omega)

end
end TetraStereo.Four.Series
