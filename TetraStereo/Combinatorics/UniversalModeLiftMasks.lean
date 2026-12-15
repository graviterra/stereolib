import TetraStereo.Combinatorics.UniversalModeLiftTemplates
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting and shifting twelve-bit masks -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

open Finset

/-- An executable finite sum with ordinary finite-sum lemmas. -/
def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem total_eq (n : Nat) (f : Nat → Nat) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    simp [total,List.range_succ]

theorem total_congr {n : Nat} {f g : Nat → Nat}
    (e : ∀ i, i < n → f i = g i) : total n f = total n g := by
  rw [total_eq,total_eq]
  exact sum_congr rfl fun i h => e i (mem_range.mp h)

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  simp only [total_eq,sum_add_distrib]

theorem total_mul (n c : Nat) (f : Nat → Nat) :
    total n (fun i => c * f i) = c * total n f := by
  simp only [total_eq,Finset.mul_sum]

theorem total_mul' (n c : Nat) (f : Nat → Nat) :
    total n (fun i => f i * c) = total n f * c := by
  simp only [total_eq,Finset.sum_mul]

theorem swap (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  simp only [total_eq]
  exact Finset.sum_comm

theorem single {n k : Nat} (h : k < n) (f : Nat → Nat) :
    total n (fun i => if i = k then f i else 0) = f k := by
  simp [total_eq,h]

theorem cycle (c : Nat) (f : Nat → Nat) :
    total 12 (fun i => f ((c+i)%12)) = total 12 f := by
  rw [total_eq,total_eq]
  refine Finset.sum_bij' (fun i _ => (c+i)%12) (fun j _ => (12-c%12+j)%12)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have := mem_range.mp hi
    dsimp only
    omega
  · intro j hj
    have := mem_range.mp hj
    dsimp only
    omega

theorem turn_bound (w k : Nat) : turn w k < 4096 :=
  Nat.lt_succ_of_le Nat.and_le_right

theorem turn_bit {w k i : Nat} (hw : w < 4096) (hk : k < 12) (hi : i < 12) :
    bit (turn w k) i = bit w ((i+k)%12) := by
  have bound : w < 2^12 := hw
  have loc : w * 4097 = 2^12*w + w := by omega
  unfold bit turn
  rw [loc,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add _ bound]
  have mask : Nat.testBit 4095 i = true := by
    rw [show 4095 = 2^12 - 1 from rfl,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [mask,Bool.and_true]
  split <;> congr 1 <;> omega

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def pop (w : Nat) : Bool := weight w == total 12 (fun i => (bit w i).toNat)

private def popBlock (i : Nat) := (List.range 256).all fun j => pop (256*i+j)

private theorem popOK0 : popBlock 0 = true := by decide +kernel
private theorem popOK1 : popBlock 1 = true := by decide +kernel
private theorem popOK2 : popBlock 2 = true := by decide +kernel
private theorem popOK3 : popBlock 3 = true := by decide +kernel
private theorem popOK4 : popBlock 4 = true := by decide +kernel
private theorem popOK5 : popBlock 5 = true := by decide +kernel
private theorem popOK6 : popBlock 6 = true := by decide +kernel
private theorem popOK7 : popBlock 7 = true := by decide +kernel
private theorem popOK8 : popBlock 8 = true := by decide +kernel
private theorem popOK9 : popBlock 9 = true := by decide +kernel
private theorem popOK10 : popBlock 10 = true := by decide +kernel
private theorem popOK11 : popBlock 11 = true := by decide +kernel
private theorem popOK12 : popBlock 12 = true := by decide +kernel
private theorem popOK13 : popBlock 13 = true := by decide +kernel
private theorem popOK14 : popBlock 14 = true := by decide +kernel
private theorem popOK15 : popBlock 15 = true := by decide +kernel

private theorem popCheck : allWords pop = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all popBlock = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    popOK0, popOK1, popOK2, popOK3, popOK4, popOK5, popOK6, popOK7,
    popOK8, popOK9, popOK10, popOK11, popOK12, popOK13, popOK14, popOK15]

theorem pop_sum {w : Nat} (hw : w < 4096) :
    weight w = total 12 (fun i => (bit w i).toNat) := by
  simpa only [pop,beq_iff_eq] using word_spec popCheck hw

theorem xorBound {a b : Nat} (ha : a < 4096) (hb : b < 4096) : a ^^^ b < 4096 :=
  Nat.xor_lt_two_pow (n:=12) ha hb

theorem andBound {a b : Nat} (ha : a < 4096) : a &&& b < 4096 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem lag_sum {w d : Nat} (hw : w < 4096) (hd : d < 12) :
    lag w d = total 12 (fun i => (delta w i d).toNat) := by
  rw [lag,pop_sum (xorBound hw (turn_bound w d))]
  apply total_congr
  intro i hi
  have e := turn_bit hw hd hi
  unfold bit at e
  simp only [bit,delta,Nat.testBit_xor,e]

theorem lag_reverse {w k : Nat} (hw : w < 4096) (hk : 0 < k) (hk' : k < 12) :
    lag w (12-k) = lag w k := by
  rw [lag_sum hw (by omega),lag_sum hw hk',← cycle k (fun i => (delta w i (12-k)).toNat)]
  apply total_congr
  intro i hi
  unfold delta
  rw [show ((k+i)%12+(12-k))%12 = i by omega,Nat.add_comm k i,Bool.xor_comm]

assert_kernel_only turn_bit
assert_kernel_only pop_sum
assert_kernel_only lag_sum
assert_kernel_only lag_reverse

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
