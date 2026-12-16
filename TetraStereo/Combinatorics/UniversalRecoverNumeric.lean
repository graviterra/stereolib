import TetraStereo.Combinatorics.UniversalRecoverDistance
import Mathlib.Tactic.Ring

/-! # Arithmetic separation of the class moments on the 210-site ring -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset


def feasible (p k w : ℕ) : Prop := w ≤ k*(210/p)+29 ∧ k*(210/p) ≤ w+29
instance (p k w : ℕ) : Decidable (feasible p k w) := by unfold feasible; infer_instance

def momentTest (p k w C : ℕ) : Prop :=
  feasible p k w ∧
    let a := w+k*(210/p)-29
    (p-k)*a^2 + k*(2*w-a)^2 ≤ 4*k*(p-k)*C

instance (p k w C : ℕ) : Decidable (momentTest p k w C) := by unfold momentTest; dsimp; infer_instance

def separatesNum (p q k l w : ℕ) :=
  let a := w+k*(210/p)-29
  let r := 210/(p*q)*l
  let b := w+29-l*(210/q)
  k*(p-k)*(4*r*w+2*r*b+b^2) < (p-k)*a^2 + k*(2*w-a)^2

instance (p q k l w : ℕ) : Decidable (separatesNum p q k l w) := by
  unfold separatesNum; dsimp; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem side_num {p k w : ℕ} (pr : p.Prime) (pn : p ∣ 210)
    (le : p ≤ 5) (lo : 0 < k) (hi : k < p) (f : feasible p k w) (hw : w ≤ 105) :
    2*k*w ≤ p*(w+k*(210/p)-29) := by
  have check : ∀ p ∈ ([2,3,5] : List ℕ), ∀ k ∈ List.range p, 0 < k →
      ∀ w ∈ List.range 106, feasible p k w → 2*k*w ≤ p*(w+k*(210/p)-29) := by decide
  have a := prime_210 pr pn
  exact check p (by simp at a ⊢; omega) k (List.mem_range.mpr hi) lo w
    (List.mem_range.mpr (Nat.lt_succ_of_le hw)) f

def Numeric (p q : ℕ) := ∀ k ∈ List.range p, 0 < k →
    ∀ l ∈ List.range q, 0 < l → ∀ w ∈ List.range 106, feasible p k w →
      feasible q l w → separatesNum p q k l w

private theorem num23 : Numeric 2 3 := by unfold Numeric; decide
private theorem num25 : Numeric 2 5 := by unfold Numeric; decide
private theorem num27 : Numeric 2 7 := by unfold Numeric; decide
private theorem num35 : Numeric 3 5 := by unfold Numeric; decide
private theorem num37 : Numeric 3 7 := by unfold Numeric; decide
private theorem num57 : Numeric 5 7 := by unfold Numeric; decide

theorem numeric {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pn : p ∣ 210) (qn : q ∣ 210)
    (lt : p < q) : Numeric p q := by
  have a := prime_210 hp pn
  have b := prime_210 hq qn
  simp at a b
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;>
    first | exact num23 | exact num25 | exact num27 | exact num35 | exact num37 | exact num57 | omega

theorem fails {p q k l w C b : ℕ} (hp : p.Prime) (hq : q.Prime) (pn : p ∣ 210)
    (qn : q ∣ 210) (lt : p < q) (a : 0 < k) (j : k < p) (c : 0 < l) (d : l < q)
    (hw : w ≤ 105) (f : feasible q l w) (cap : 2*b+l*(210/q) ≤ w+29)
    (up : C ≤ 210/(p*q)*l*(w+b)+b^2) : ¬ momentTest p k w C := by
  rintro ⟨fk,h⟩
  have z := numeric hp hq pn qn lt k (List.mem_range.mpr j) a l (List.mem_range.mpr d) c
    w (List.mem_range.mpr (Nat.lt_succ_of_le hw)) fk f
  let r := 210/(p*q)*l
  let B := w+29-l*(210/q)
  have bb : 2*b ≤ B := by unfold B; omega
  have ub : 4*C ≤ 4*r*w+2*r*B+B^2 := by
    calc
      _ ≤ 4*(r*(w+b)+b^2) := Nat.mul_le_mul_left _ up
      _ = 4*r*w+2*r*(2*b)+(2*b)^2 := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ bb) _) (Nat.pow_le_pow_left bb _)
  apply Nat.not_le_of_gt z
  refine h.trans ?_
  rw [show 4*k*(p-k)*C = k*(p-k)*(4*C) by ring]
  exact Nat.mul_le_mul_left _ ub

assert_kernel_only side_num
assert_kernel_only numeric
assert_kernel_only fails
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
