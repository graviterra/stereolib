import TetraStereo.KernelOnly
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Midpoint shifts from ordered marked tuples. An elementary binomial convolution
replaces logarithms and exponential series in the first-disagreement calculation. -/

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {K : Type*} [Field K]

def B (X : Finset K) (n : ℕ) : K := ∑ a ∈ X, ∑ c ∈ X, (a-c)^n
def C (X : Finset K) (n : ℕ) : K := ∑ a ∈ X, ∑ c ∈ X, (a-c)^n*(a+c)
def D (X : Finset K) (n : ℕ) : K := ∑ a ∈ X, ∑ c ∈ X, (a-c)^n*(a+c)^2

def four (X : Finset K) (i j : ℕ) : K :=
  ∑ a ∈ X, ∑ c ∈ X, ∑ d ∈ X, ∑ e ∈ X,
    (a-c)^i*(d-e)^j*((a+c)-(d+e))^2

theorem four_expand (X : Finset K) (i j : ℕ) :
    four X i j = B X i * D X j + B X j * D X i - 2 * C X i * C X j := by
  rw [mul_comm (B X i), mul_assoc (2 : K), mul_comm (C X i)]
  unfold four B C D
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  ring

/-- A visible frequency means equality of the weighted four-site sums. -/
def Visible (X Y : Finset K) (n : ℕ) :=
  ∀ i j : ℕ, i+j+2 = n → four X i j = four Y i j

theorem mixed {X Y : Finset K} (pairs : B X = B Y) (i j : ℕ)
    (h : Visible X Y (i+j+2)) :
    B X i * (D X j-D Y j) + B X j * (D X i-D Y i) =
      2 * (C X i*C X j-C Y i*C Y j) := by
  have e := h i j rfl
  rw [four_expand, four_expand, ← pairs] at e
  linear_combination e

/-- Symmetric quadruple law. -/
theorem swap (X : Finset K) (n : ℕ) :
    (∑ i ∈ range (n+1), four X i (n-i) * (n.choose i : K)) =
    ∑ i ∈ range (n+1),
      (B X (i+2)*B X (n-i) + B X i*B X (n-i+2) -
         2*B X (i+1)*B X (n-i+1)) * (n.choose i : K) := by
  have law (a c d e : K) :
      (∑ i ∈ range (n+1), (a-c)^i*(d-e)^(n-i)*((a+c)-(d+e))^2*(n.choose i : K)) =
      ((a-c)+(d-e))^n*((a+c)-(d+e))^2 := by
    rw [add_pow,sum_mul]
    apply sum_congr rfl
    intros
    ring
  have law' (a c d e : K) :
      (∑ i ∈ range (n+1),
        ((a-c)^(i+2)*(d-e)^(n-i) + (a-c)^i*(d-e)^(n-i+2) -
         2*((a-c)^(i+1)*(d-e)^(n-i+1))) * (n.choose i : K)) =
      ((a-c)+(d-e))^n*((a-c)-(d-e))^2 := by
    rw [add_pow,sum_mul]
    apply sum_congr rfl
    intros
    ring
  have exchange (f : ℕ → K → K → K → K → K) :
      (∑ i ∈ range (n+1), ∑ a ∈ X, ∑ c ∈ X, ∑ d ∈ X, ∑ e ∈ X, f i a c d e) =
      ∑ a ∈ X, ∑ c ∈ X, ∑ d ∈ X, ∑ e ∈ X, ∑ i ∈ range (n+1), f i a c d e := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_comm
  unfold four B
  simp only [mul_assoc (2 : K), sum_mul, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  rw [exchange,exchange]
  simp only [law,law']
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_comm (s := X) (t := X) (f := fun c d =>
    ∑ e ∈ X, ((d-e)+(a-c))^n*((d-e)-(a-c))^2)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
  rw [show a-e+(d-c) = d-e+(a-c) by ring, show (a+e-(d+c))^2 = (d-e-(a-c))^2 by ring]

assert_kernel_only four_expand
assert_kernel_only mixed
assert_kernel_only swap

end
end TetraStereo.Four.Midpoint
