import TetraStereo.Combinatorics.UniversalRecoverFibers
import TetraStereo.Combinatorics.UniversalRecoverDensity

/-!
# Pooled discrepancies determine second moments of residue counts

Every ordered pair in one residue class modulo p is sampled p times by
a step p times a uniformly enumerated displacement. Counting the pairs
of up sites gives the sum of squares of the residue counts.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset
variable {n p : ℕ} [NeZero n]

def counts (w : ZMod n → Bool) (p : ℕ) (i : Fin p) : ℕ :=
  (univ.filter fun j => w j = true ∧ j.val % p = i.val).card

def mom (w : ZMod n → Bool) (p : ℕ) : ℕ := ∑ i : Fin p, (counts w p i)^2

private def residue (pn : p ∣ n) (j : ZMod n) : Fin p :=
  ⟨j.val % p,Nat.mod_lt _ (Nat.pos_of_dvd_of_pos pn (NeZero.pos n))⟩

private theorem weighted (w : ZMod n → Bool) (pn : p ∣ n) (f : Fin p → ℕ) :
    (∑ j ∈ univ.filter (fun j => w j = true), f (residue pn j)) =
      ∑ i, counts w p i * f i := by
  rw [← Finset.sum_fiberwise' _ (residue pn) f]
  apply sum_congr rfl
  intro i _
  rw [sum_const,smul_eq_mul]
  have eq (j : ZMod n) : residue pn j = i ↔ j.val % p = i.val := Fin.ext_iff
  simp only [filter_filter,eq,counts]

theorem sum_counts (w : ZMod n → Bool) (pn : p ∣ n) :
    ∑ i : Fin p, counts w p i = upCount w := by
  simpa [upCount] using (weighted w pn (fun _ => 1)).symm

theorem same_residue (pn : p ∣ n) (i j : ZMod n) :
    p ∣ (j-i).val ↔ j.val % p = i.val % p := by
  have e : ((j-i).val + i.val)%p = j.val%p := by
    rw [← Nat.mod_mod_of_dvd _ pn,← ZMod.val_add,sub_add_cancel]
  constructor
  · intro h
    rw [← e,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod]
  intro h
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' i.val
  rw [zero_add]
  exact e.trans h

private def up (b : Bool) : ℕ := if b = true then 1 else 0

private theorem row (w : ZMod n → Bool) (pn : p ∣ n) (i : ZMod n) :
    (∑ d : ZMod n, up (w (i+p*d))) = p * counts w p (residue pn i) := by
  have fiber (j : ZMod n) :
      (univ.filter (fun d : ZMod n => i + p*d = j)).card =
        if j.val % p = i.val % p then p else 0 := by
    have eq : univ.filter (fun d : ZMod n => i + p*d = j) =
        univ.filter (fun d : ZMod n => p*d = j-i) := by
      ext d
      simp only [mem_filter,eq_sub_iff_add_eq,add_comm i]
    simp only [eq,fiber_multiple pn,same_residue pn]
  rw [← Finset.sum_fiberwise' univ (fun d : ZMod n => i + p*d) (fun j => up (w j)),
    counts,card_filter,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_const,smul_eq_mul,fiber]
  by_cases h : j.val % p = i.val % p <;> simp [h,up,residue]

private theorem correlation (w : ZMod n → Bool) (pn : p ∣ n) :
    (∑ d : ZMod n, ∑ j : ZMod n, up (w j) * up (w (j+p*d))) = p * mom w p := by
  rw [sum_comm]
  simp only [← mul_sum,row w pn]
  rw [mom]
  simp only [pow_two]
  rw [← weighted w pn (counts w p),mul_sum,sum_filter]
  apply sum_congr rfl
  intro j _
  cases w j <;> simp [up]

private theorem discrepancy (a b : Bool) :
    (if a ≠ b then 1 else 0) + 2*(up a * up b) = up a + up b := by
  cases a <;> cases b <;> decide

theorem spread_mom (w : ZMod n → Bool) (pn : p ∣ n) :
    spread w p + 2*p*mom w p = 2*p*((n/p)*upCount w) := by
  have total : ∑ j, up (w j) = upCount w := by simp only [up,← card_filter,upCount]
  have shift (d : ZMod n) : ∑ j, up (w (j+p*d)) = upCount w :=
    (Equiv.sum_comp (Equiv.addRight (p*d)) (fun j => up (w j))).trans total
  rw [Nat.mul_assoc 2 p (mom w p),← correlation w pn,spread]
  simp only [mul_sum,← sum_add_distrib,discrepancy]
  simp only [sum_add_distrib,shift,total,sum_const,smul_eq_mul,card_univ,ZMod.card]
  rw [Nat.mul_assoc 2,← Nat.mul_assoc p,Nat.mul_div_cancel' pn,Nat.two_mul]

assert_kernel_only sum_counts
assert_kernel_only same_residue
assert_kernel_only spread_mom
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
