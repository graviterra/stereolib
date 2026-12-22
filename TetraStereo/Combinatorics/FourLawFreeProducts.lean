import TetraStereo.Combinatorics.FourLawFreeWeights
import TetraStereo.Combinatorics.FourLawFreeTriangle

/-! The discrepancy between products of three power sums at total degree
twice the group order lies on a strict triangle. Free slots annihilate all
the binomial tests needed for this triangle, even at the boundary h⁴=p-1. -/

namespace TetraStereo.Four.Midpoint.Free
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {u : ZMod p}

def prod2 (X : Finset (ZMod p)) (x y : ℕ) : ZMod p :=
  S X x * S X y * S X (2*(p-1)-(x+y))

def gap (X Y : Finset (ZMod p)) (x y : ℕ) := prod2 X x y - prod2 Y x y

theorem translated (X : Finset (ZMod p)) (c : ZMod p) {r : ℕ} (lt : r < p) :
    (∑ a ∈ X, (a-c)^r) =
      ∑ x ∈ range p, S X x * c^(r-x) * alt p r x := by
  have eq : (∑ x ∈ range (r+1), S X x*c^(r-x)*alt p r x) =
      ∑ x ∈ range p, S X x*c^(r-x)*alt p r x := by
    refine sum_subset (range_mono lt) ?_
    intro x _ hx
    have le : r<x := by rw [mem_range] at hx; omega
    simp [alt,Nat.choose_eq_zero_of_lt le]
  rw [← eq]
  simp only [sub_eq_add_neg,add_pow,alt,S,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  rw [neg_pow]
  ring

theorem expand (X : Finset (ZMod p)) {i r s : ℕ} (lr : r<p) (ls : s<p)
    (bal : i+(r+s)=2*(p-1)) :
    mixed X i r s =
      ∑ x ∈ range p, ∑ y ∈ range p, prod2 X x y * alt p r x * alt p s y := by
  have unroll :
      mixed X i r s = ∑ c ∈ X, c^i*((∑ a ∈ X, (a-c)^r)*(∑ b ∈ X, (b-c)^s)) := by
    simp only [mixed,sum_mul]
    simp only [mul_sum]
  rw [unroll]
  simp only [translated X _ lr,translated X _ ls,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases ex : r<x
  · simp [alt,Nat.choose_eq_zero_of_lt ex]
  by_cases ey : s<y
  · simp [alt,Nat.choose_eq_zero_of_lt ey]
  have e : 2*(p-1)-(x+y) = i+(r-x)+(s-y) := by omega
  rw [prod2,e,show S X (i+(r-x)+(s-y)) = ∑ c ∈ X, c^(i+(r-x)+(s-y)) from rfl,mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [pow_add,pow_add]
  ring

theorem vanish (tie : SixCounts X Y) (cen : Centered X Y)
    (nu : u ≠ 0) (sx : dilate u X = X) {n : ℕ} (le : n ≤ (orderOf u)^3) (small : n ≤ p) :
    Vanish (gap X Y) n := by
  intro i j lt
  have e := second tie cen nu sx (i+j) (p-1-i) (p-1-j) (by omega) (by omega) (by omega)
  rw [expand _ (by omega) (by omega) (by omega),expand _ (by omega) (by omega) (by omega)]
    at e
  simp only [gap,sub_mul,sum_sub_distrib,e,sub_self]

theorem spectrum (nu : u ≠ 0) (sx : dilate u X = X) {x : ℕ} (nd : ¬ orderOf u ∣ x) :
    S X x = 0 := by
  have e := rescale nu sx 1 (fun a => a^x)
  simp only [pow_one,mul_pow,← mul_sum] at e
  by_contra ne
  exact nd (orderOf_dvd_of_pow_eq_one (mul_right_cancel₀ ne (e.trans (one_mul _).symm)))

theorem period (X : Finset (ZMod p)) {i : ℕ} (hi : 0 < i) :
    S X (i+(p-1)) = S X i := by
  refine sum_congr rfl fun x _ => ?_
  rw [pow_add]
  by_cases z : x = 0
  · simp [z,zero_pow hi.ne']
  rw [ZMod.pow_card_sub_one_eq_one z,mul_one]

def First (X Y : Finset (ZMod p)) : Prop :=
  ∀ i j k, i+j+k=p-1 → S X i * S X j * S X k = S Y i * S Y j * S Y k

theorem First.pair (f : First X Y) (cen : Centered X Y) (i j : ℕ)
    (bal : i+j=p-1) : S X i * S X j = S Y i * S Y j := by
  have e := f i j 0 (by omega)
  rw [S_zero,S_zero,← cen.size] at e
  exact mul_right_cancel₀ (size_ne cen) e

theorem First.top (f : First X Y) (cen : Centered X Y) : S X (p-1) = S Y (p-1) := by
  have e := f.pair cen (p-1) 0 rfl
  rw [S_zero,S_zero,← cen.size] at e
  exact mul_right_cancel₀ (size_ne cen) e

theorem support (tie : SixCounts X Y) (cen : Centered X Y)
    (nu : u ≠ 0) (sx : dilate u X = X) (f : First X Y)
    (x y : ℕ) (hx : x<p) (hy : y<p) (ne : gap X Y x y ≠ 0) :
    orderOf u ∣ x ∧ orderOf u ∣ y ∧ x < p-1 ∧ y < p-1 ∧ p-1 < x+y := by
  have sy := (tie.stabilizer nu cen.cx cen.cy).mp sx
  rw [gap,Ne,sub_eq_zero,prod2,prod2] at ne
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra nd
    exact ne (by simp [spectrum nu sx nd,spectrum nu sy nd])
  · by_contra nd
    exact ne (by simp [spectrum nu sx nd,spectrum nu sy nd])
  · by_contra bad
    apply ne
    rw [show x = p-1 by omega,f.top cen,mul_assoc,mul_assoc,
      f.pair cen y (2*(p-1)-(p-1+y)) (by omega)]
  · by_contra bad
    apply ne
    rw [show y = p-1 by omega,f.top cen,mul_comm (S X x),mul_comm (S Y x),mul_assoc,mul_assoc,
      f.pair cen x (2*(p-1)-(x+(p-1))) (by omega)]
  · by_contra bad
    apply ne
    by_cases e : x+y=p-1
    · rw [show 2*(p-1)-(x+y) = p-1 by omega,f.top cen,f.pair cen x y e]
    have lt : 0 < p-1-(x+y) := by omega
    rw [show 2*(p-1)-(x+y) = p-1-(x+y)+(p-1) by omega,period X lt,period Y lt]
    exact f _ _ _ (by omega)

/-- The first and second diagonals of the power-sum products agree. -/
theorem diagonals (tie : SixCounts X Y) (cen : Centered X Y) (nu : u ≠ 0)
    (sx : dilate u X = X) (h : 2 ≤ orderOf u) (bound : p-1 ≤ (orderOf u)^4) :
    First X Y ∧ ∀ x y, x<p → y<p → gap X Y x y = 0 := by
  have hh : 0 < orderOf u := by omega
  obtain ⟨n,sz⟩ := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nu)
  have le : n ≤ (orderOf u)^3 := by
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [← sz,← pow_succ']
    exact bound
  have small : n ≤ p := (Nat.le_mul_of_pos_left n hh).trans (by omega)
  have many : p-1 < (orderOf u)^5 := by
    exact lt_of_le_of_lt bound (Nat.pow_lt_pow_right (by omega) (by decide))
  have f : First X Y := first tie cen nu sx many
  exact ⟨f,triangle sz.symm hh (vanish tie cen nu sx le small) (support tie cen nu sx f)⟩

assert_kernel_only diagonals
#print axioms diagonals
end
end TetraStereo.Four.Midpoint.Free
