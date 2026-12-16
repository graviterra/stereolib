import TetraStereo.KernelOnly
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The continuous separation threshold for two competing pulses

Measure counts in units of one joint residue class modulo 5 and 7.
A 7-pulse contributes one unit to each of five rows. Damage leaves
a vector `h` of surviving masses and a vector `d` of additions.
The 5-pulse competitor starts with seven units in a single row.
The sharp separation estimate needs the fractional penalty only
between two and three surviving units.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Critical
open Finset

noncomputable section

def sigma : ℝ := (1 + 2 * Real.sqrt 46) / 3

theorem threshold : 29/6 < sigma ∧ sigma < 5 ∧ 3*sigma^2 = 2*sigma+61 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 46)
  have hn := Real.sqrt_nonneg 46
  unfold sigma
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- A floor-free concentration inequality. Interpolation of a single
variable between its two endpoints yields adjacent integer indices. -/
theorem penalty {ι : Type*} (S : Finset ι) (h : ι → ℝ)
    (hs : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (k : ℕ) :
    ((∑ i ∈ S, h i) - k) * (k + 1 - ∑ i ∈ S, h i)
      ≤ ∑ i ∈ S, h i * (1 - h i) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by rw [sub_zero]; exact add_nonneg (Nat.cast_nonneg _) zero_le_one)
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    cases k with
    | zero =>
      have a := ih 0
      push_cast at a ⊢
      nlinarith only [a, mul_nonneg (hs i).1 (sum_nonneg (s := S) (fun j _ => (hs j).1))]
    | succ k =>
      have a := mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr (hs i).2)
      have b := mul_le_mul_of_nonneg_left (ih k) (hs i).1
      push_cast at a ⊢
      linarith only [a,b]

variable {ι : Type*} [Fintype ι]

/-- Both upper estimates for damaged row energy, including a strengthening
at the middle two counts. The parameter `c` need only bound survivors
from below. -/
theorem upper (h d : ι → ℝ) (hs : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (hd : ∀ i, 0 ≤ d i)
    {z c : ℝ} (mass : (∑ i, h i) + (∑ i, d i) = z) (hc : c ≤ ∑ i, h i) :
    let C := ∑ i, (h i+d i)^2
    let U := z + (z-c) + (z-c)^2
    C ≤ U ∧ (c ≤ 3 → C ≤ U - (c-2)*(3-c)) := by
  let H := ∑ i, h i
  let D := ∑ i, d i
  let P := ∑ i, h i * (1 - h i)
  have per (i : ι) : (h i + d i)^2 ≤ h i - h i*(1-h i) + 2*d i + (d i)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hs i).2) (hd i)]
  have sum := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum] at sum
  have base : (∑ i, (h i+d i)^2) ≤ H-P+2*D+D^2 :=
    sum.trans (add_le_add_right (sum_sq_le_sq_sum_of_nonneg (fun i _ => hd i)) _)
  have pos : 0 ≤ D := sum_nonneg (fun i _ => hd i)
  have weak : 0 ≤ P :=
    sum_nonneg (fun i _ => mul_nonneg (hs i).1 (sub_nonneg.mpr (hs i).2))
  have strong : (H-2)*(3-H) ≤ P := by
    have t := penalty univ h hs 2
    norm_num at t
    exact t
  have hc' : 0 ≤ H-c := sub_nonneg.mpr hc
  rw [← mass]
  change _ ≤ H+D+(H+D-c)+(H+D-c)^2 ∧ (c ≤ 3 → _ ≤ H+D+(H+D-c)+(H+D-c)^2-(c-2)*(3-c))
  constructor
  · linarith only [base, weak, mul_nonneg hc' (show 0 ≤ 1+2*D+(H-c) by linarith)]
  intro c3
  linarith only [base, strong, mul_nonneg hc' (show 0 ≤ 3-c+D by linarith)]

def lower (z s : ℝ) : ℝ := (z+7-s)^2/4 + (z-7+s)^2/16

/-- At the critical radius the 7-pulse energy cannot exceed the
5-pulse test. We use only the penalty across the single interval [2,3]. -/
theorem critical_upper (h d : ι → ℝ) (hs : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (hd : ∀ i, 0 ≤ d i)
    {z : ℝ} (mass : (∑ i, h i) + (∑ i, d i) = z)
    (damage : 5 - (∑ i, h i) + (∑ i, d i) ≤ sigma) :
    (∑ i, (h i+d i)^2) ≤ lower z sigma := by
  let c := (z + 5 - sigma)/2
  let U := z + (z-c) + (z-c)^2
  let t := 3*(5-sigma)/2
  obtain ⟨lo,hi,eq⟩ := threshold
  have ht : 0 ≤ t ∧ t ≤ 1/4 := by unfold t; constructor <;> linarith
  have gap : lower z sigma - U = (c-3)^2/4 + t*(c-3) := by
    unfold lower U t c
    linarith only [eq]
  have hc : c ≤ ∑ i, h i := by unfold c; linarith only [mass,damage]
  obtain ⟨weak,strong⟩ := upper h d hs hd mass hc
  rcases le_total 3 c with a|a
  · apply weak.trans
    change U ≤ _
    linarith only [gap, sq_nonneg (c-3), mul_nonneg ht.1 (sub_nonneg.mpr a)]
  rcases le_total c 2 with b|b
  · apply weak.trans
    change U ≤ _
    linarith only [gap, mul_nonneg (show 0 ≤ 3-c by linarith)
      (show 0 ≤ (3-c)/4-t by linarith [ht.2])]
  apply (strong a).trans
  change U-(c-2)*(3-c) ≤ _
  linarith only [gap, mul_nonneg (sub_nonneg.mpr a)
    (show 0 ≤ 3*(c-2)/4+1/4-t by linarith [ht.2])]

theorem lower_strict {z s t : ℝ} (hz : 0 ≤ z) (st : s < t) (ht : t ≤ 5) :
    lower z t < lower z s := by
  unfold lower
  linarith only [mul_pos (sub_pos.mpr st) (show 0 < 6*z+70-5*(s+t) by linarith)]

/-- A damaged 7-pulse cannot pass the 5-pulse test below the threshold. -/
theorem separates (h d : ι → ℝ) (hs : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (hd : ∀ i, 0 ≤ d i)
    {z s : ℝ} (mass : (∑ i, h i) + (∑ i, d i) = z)
    (damage : 5 - (∑ i, h i) + (∑ i, d i) ≤ s) (radius : s < sigma) :
    (∑ i, (h i+d i)^2) < lower z s := by
  have pos : 0 ≤ z := mass ▸ add_nonneg (sum_nonneg (fun i _ => (hs i).1))
    (sum_nonneg (fun i _ => hd i))
  exact (critical_upper h d hs hd mass (damage.trans radius.le)).trans_lt
    (lower_strict pos radius threshold.2.1.le)

assert_kernel_only threshold
assert_kernel_only penalty
assert_kernel_only upper
assert_kernel_only critical_upper
assert_kernel_only lower_strict
assert_kernel_only separates
end
end TetraStereo.Combinatorics.Universal.Recover.Critical
