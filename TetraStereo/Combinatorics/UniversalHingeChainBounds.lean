import TetraStereo.Combinatorics.UniversalHingeRoom
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Extrema for positive chains

The lower endpoint is the excess of the longest segment over all
remaining lengths combined, truncated at zero. This definition also
gives the correct lower endpoint for a singleton. -/

namespace TetraStereo.Combinatorics.Universal.Hinge

def longest : List ℚ → ℚ
  | [] => 0
  | x :: xs => max x (longest xs)

def chainLow (xs : List ℚ) := max 0 (2 * longest xs - xs.sum)

theorem longest_upper (xs : List ℚ) {R : ℚ} (hr : 0 ≤ R) (ok : ∀ x ∈ xs, x ≤ R) :
    longest xs ≤ R := by
  induction xs with
  | nil => exact hr
  | cons x xs ih =>
    rw [longest]
    exact max_le (ok x (List.mem_cons_self ..)) (ih (fun y m => ok y (List.mem_cons_of_mem _ m)))

theorem chain_sum (xs : List ℚ) (pos : ∀ x ∈ xs, 0 < x) :
    0 ≤ xs.sum ∧ longest xs ≤ xs.sum := by
  induction xs with
  | nil => simp [longest]
  | cons x xs ih =>
    obtain ⟨s,l⟩ := ih (fun y m => pos y (List.mem_cons_of_mem _ m))
    have hx := pos x (List.mem_cons_self ..)
    rw [List.sum_cons,longest]
    exact ⟨by linarith,max_le (by linarith) (by linarith)⟩

theorem chain_strict (x y : ℚ) (xs : List ℚ) (pos : ∀ z ∈ x::y::xs, 0 < z) :
    chainLow (x::y::xs) < (x::y::xs).sum := by
  have hx := pos x (List.mem_cons_self ..)
  have hy := pos y (by simp)
  have s := (chain_sum xs (fun z m => pos z (by simp [m]))).1
  have f : 0 < (y::xs).sum := by rw [List.sum_cons]; linarith
  have l := (chain_sum (y::xs) (fun z m => pos z (List.mem_cons_of_mem _ m))).2
  have t : longest (x::y::xs) < x + (y::xs).sum := by
    rw [longest]
    exact max_lt (by linarith) (by linarith)
  rw [chainLow,List.sum_cons]
  exact max_lt (by linarith) (by linarith)

theorem chainLow_single (x : ℚ) (hx : 0 < x) : chainLow [x] = x := by
  simp only [chainLow,longest,max_eq_left hx.le,List.sum_cons,List.sum_nil,add_zero]
  exact max_eq_right (by linarith) |>.trans (by linarith)

theorem chainLow_step (x : ℚ) (xs : List ℚ) (hx : 0 < x) :
    max (max (x-xs.sum) (chainLow xs-x)) 0 = chainLow (x::xs) := by
  let M := longest xs
  let s := xs.sum
  rw [chainLow,chainLow,List.sum_cons,longest]
  change max (max (x-s) (max 0 (2*M-s)-x)) 0 = max 0 (2*max x M-(x+s))
  rcases le_total x M with e|e
  · rw [max_eq_right e]
    rcases le_total 0 (2*M-s) with f|f
    · rw [max_eq_right f,max_eq_right (show x-s ≤ 2*M-s-x by linarith),
        max_comm,show 2*M-s-x = 2*M-(x+s) by linarith]
    rw [max_eq_left f,max_eq_right (show max (x-s) (0-x) ≤ 0 by
      exact max_le (by linarith) (by linarith)),max_eq_left (by linarith)]
  rw [max_eq_left e]
  rcases le_total 0 (2*M-s) with f|f
  · rw [max_eq_right f,max_eq_left (show 2*M-s-x ≤ x-s by linarith),
      max_comm,show x-s = 2*x-(x+s) by linarith]
  rw [max_eq_left f,max_assoc,max_eq_right (show 0-x ≤ 0 by linarith),
    max_comm,show x-s = 2*x-(x+s) by linarith]

assert_kernel_only longest_upper
assert_kernel_only chain_sum
assert_kernel_only chain_strict
assert_kernel_only chainLow_single
assert_kernel_only chainLow_step
end TetraStereo.Combinatorics.Universal.Hinge
