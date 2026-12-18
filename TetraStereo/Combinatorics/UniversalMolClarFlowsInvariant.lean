import TetraStereo.Combinatorics.UniversalMolClarFlowsKernel

/-! # Conservation of weighted sums in the sparse sweep

Neither sortedness nor a uniqueness assumption is needed for
correctness. Merging equal keys and deleting impossible residuals
preserves the weighted count of completions.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

variable {d a : ℕ}

def payment (a : ℕ) (f : ℕ → ℕ) (u : ℕ) := if a ≤ u then f (u-a) else 0

def branch (row : Row) (f : ℕ → ℕ) (u : ℕ) :=
  (row.map fun a => payment a f u).sum

def ways : List Row → ℕ → ℕ
  | [] => zeroCost
  | row :: rows => branch row (ways rows)

theorem score_combine (f : ℕ → ℕ) (x y : Bag) :
    score f (combine x y) = score f x + score f y := by
  induction x generalizing y with
  | nil => simp [combine,score]
  | cons a xs ih =>
    rw [combine,score]
    induction y with
    | nil => simp only [combineHead,score,ih,add_zero]
    | cons b ys inner =>
      rw [combineHead]
      split
      · rw [score,ih,add_assoc]
      split
      next eq =>
        rw [score,ih,score,eq,add_mul]
        omega
      rw [score,inner,score]
      omega

theorem score_shift (f : ℕ → ℕ) (h : ∀ u, f u ≠ 0 → d ∣ u) (a : ℕ) (b : Bag) :
    score f (shift d a b) = score (payment a f) b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    rw [shift,score]
    split
    next ok => rw [score,ih,payment,if_pos ok.1]
    next no =>
      rw [ih,payment]
      split
      next le =>
        have z : f (x.1 - a) = 0 := by
          by_contra n
          exact no ⟨le,Nat.mod_eq_zero_of_dvd (h _ n)⟩
        rw [z,mul_zero,zero_add]
      rw [mul_zero,zero_add]

theorem score_step (f : ℕ → ℕ) (h : ∀ u, f u ≠ 0 → d ∣ u) (b : Bag) (row : Row) :
    score f (step d b row) = score (branch row f) b := by
  induction row with
  | nil =>
    simp only [step,score]
    induction b with
    | nil => rfl
    | cons x xs ih => rw [score,← ih];simp [branch]
  | cons a row ih =>
    rw [step,score_combine,ih,score_shift f h]
    clear ih
    induction b with
    | nil => simp [score]
    | cons x xs g =>
      rw [score,score,score]
      have e : branch (a :: row) f x.1 = payment a f x.1 + branch row f x.1 := by simp [branch]
      rw [e,mul_add,← g]
      omega

theorem branch_dvd (f : ℕ → ℕ) (h : ∀ u, f u ≠ 0 → d ∣ u) (row : Row)
    (u : ℕ) (nz : branch row f u ≠ 0) : row.foldr Nat.gcd d ∣ u := by
  induction row with
  | nil => simp [branch] at nz
  | cons a row ih =>
    have eq : branch (a :: row) f u = payment a f u + branch row f u := by simp [branch]
    rw [eq] at nz
    rw [List.foldr_cons]
    by_cases z : payment a f u = 0
    · rw [z,zero_add] at nz
      exact (Nat.gcd_dvd_right ..).trans (ih nz)
    have le : a ≤ u := by by_contra g;simp [payment,g] at z
    rw [payment,if_pos le] at z
    have sub : row.foldr Nat.gcd d ∣ d := by
      clear ih eq nz z
      induction row with
      | nil => exact dvd_rfl
      | cons b l rest => exact (Nat.gcd_dvd_right ..).trans rest
    have t := (Nat.gcd_dvd_right a _).trans (sub.trans (h _ z))
    exact (Nat.sub_add_cancel le) ▸ (dvd_add t (Nat.gcd_dvd_left ..))

theorem ways_dvd (rows : List Row) (u : ℕ) (nz : ways rows u ≠ 0) : divisor rows ∣ u := by
  induction rows generalizing u with
  | nil =>
    have e : u = 0 := by by_contra h;simp [ways,zeroCost,h] at nz
    exact e ▸ dvd_zero _
  | cons row rows ih =>
    exact branch_dvd _ ih row _ nz

theorem sweep_score (rows : List Row) (b : Bag) : sweep rows b = score (ways rows) b := by
  induction rows generalizing b with
  | nil => rfl
  | cons row rows ih => rw [sweep,ih,score_step _ (ways_dvd rows),ways]

theorem count_eq (rows : List Row) (u : ℕ) : count rows u = ways rows u := by
  rw [count,sweep_score,score,score,one_mul,add_zero]

assert_kernel_only score_combine
assert_kernel_only score_shift
assert_kernel_only ways_dvd
assert_kernel_only sweep_score
assert_kernel_only count_eq
end TetraStereo.Clar.Flows
