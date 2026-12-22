import TetraStereo.Combinatorics.FourLawSZShiftTriples
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Group.TypeTags.Finite

/-! Registered counts, and evaluation of the two scalar triple moments by rays. -/

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def tick (X : Finset (ZMod p)) (a : ZMod p) : ℤ := if a ∈ X then 1 else 0

def marks (X : Finset (ZMod p)) (d j : ZMod p) : ℤ :=
  ∑ b, tick X b * tick X (b+d) * tick X (b+j*d)

def pairs (X : Finset (ZMod p)) (d : ZMod p) : ℤ :=
  ∑ b, tick X b * tick X (b+d)

theorem tick_sum (X : Finset (ZMod p)) (f : ZMod p → ZMod p) :
    ∑ a ∈ X, f a = ∑ a, (tick X a : ZMod p)* f a := by
  have eq : X = univ.filter (fun x => x ∈ X) := by ext; simp
  conv_lhs => rw [eq,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ X <;> simp [tick, ha]

theorem B_orbit (X : Finset (ZMod p)) (i : ℕ) :
    B X i = ∑ d, d^i * (pairs X d : ZMod p) := by
  unfold B pairs
  conv_lhs => rw [sum_comm]
  simp only [tick_sum X, Int.cast_sum, Int.cast_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft b)]
  refine sum_congr rfl fun d _ => ?_
  rw [show Equiv.addLeft b d = b+d by rfl, add_sub_cancel_left]
  ring

theorem B_of_pairs {X Y : Finset (ZMod p)} (h : pairs X = pairs Y) : B X = B Y := by
  funext i
  rw [B_orbit, B_orbit, h]

theorem steps_sum (f : ZMod p → ZMod p) (zero : f 0 = 0) :
    (∑ a, f a) = ∑ d : Additive (ZMod p)ˣ, f d.toMul.val := by
  symm
  refine Fintype.sum_of_injective (fun d : Additive (ZMod p)ˣ => d.toMul.val) ?_ _ _ ?_
    (fun _ => rfl)
  · intro x y h
    exact Additive.toMul.injective (Units.ext h)
  · intro x nx
    by_cases h : x = 0
    · rwa [h]
    exact (nx ⟨Additive.ofMul (Units.mk0 x h),rfl⟩).elim

/-- The ordered pair a,b fixes the step. Zero-step terms must vanish. -/
theorem rays (f : ZMod p → ZMod p → ZMod p → ZMod p) (zero : ∀ b c, f b b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) =
    ∑ j, ∑ d : Additive (ZMod p)ˣ, ∑ b, f (b+d.toMul.val) b (b+j*d.toMul.val) := by
  have row (b : ZMod p) :
      (∑ a, ∑ c, f a b c) =
      ∑ d : Additive (ZMod p)ˣ, ∑ j, f (b+d.toMul.val) b (b+j*d.toMul.val) := by
    rw [← Equiv.sum_comp (Equiv.addLeft b)]
    change (∑ d, ∑ c, f (b+d) b c) = _
    rw [steps_sum _ (by simp [zero])]
    refine sum_congr rfl fun d _ => ?_
    exact (Equiv.sum_comp ((Equiv.mulRight₀ d.toMul.val d.toMul.ne_zero).trans
      (Equiv.addLeft b)) (f (b+d.toMul.val) b)).symm
  rw [sum_comm]
  simp_rw [row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_comm

theorem sum3_orbit (X : Finset (ZMod p)) (i r : ℕ) (hi : 0 < i) :
    (∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, (a-b)^i*(a+b-2*c)^r) =
    ∑ j : ZMod p, (1-2*j)^r * ∑ d : Additive (ZMod p)ˣ,
      d.toMul.val^(i+r) * (marks X d.toMul.val j : ZMod p) := by
  simp only [tick_sum X, mul_sum]
  rw [rays _ (by intros; simp [zero_pow hi.ne'])]
  simp only [marks,Int.cast_sum,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  rw [show b+d.toMul.val-b = d.toMul.val by ring,
      show b+d.toMul.val+b-2*(b+j*d.toMul.val) = (1-2*j)*d.toMul.val by ring,
      mul_pow,pow_add]
  ring

theorem H_orbit (X : Finset (ZMod p)) (i : ℕ) (hi : 0 < i) :
    H X i = ∑ j : ZMod p, (1-2*j) * ∑ d : Additive (ZMod p)ˣ,
      d.toMul.val^(i+1) * (marks X d.toMul.val j : ZMod p) := by
  simpa only [pow_one,H] using sum3_orbit X i 1 hi

theorem J_orbit (X : Finset (ZMod p)) (i : ℕ) (hi : 0 < i) :
    J X i = ∑ j : ZMod p, (1-2*j)^2 * ∑ d : Additive (ZMod p)ˣ,
      d.toMul.val^(i+2) * (marks X d.toMul.val j : ZMod p) :=
  sum3_orbit X i 2 hi

assert_kernel_only H_orbit
assert_kernel_only J_orbit
assert_kernel_only B_of_pairs

end
end TetraStereo.Four.Midpoint
