import TetraStereo.Combinatorics.UniversalMolClarCounts

/-! # Sparse counting of exact additive weights

At each step a row offers several integer costs. A state records
a residual and its multiplicity. Merging equal residuals preserves
all weighted sums. Pruning by divisibility uses the gcd of the
remaining costs, including gcd zero for the empty suffix.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

abbrev Row := List ℕ
abbrev Bag := List (ℕ × ℕ)

def divisor : List Row → ℕ
  | [] => 0
  | row :: rows => row.foldr Nat.gcd (divisor rows)

def combineHead (x : ℕ × ℕ) (next : Bag → Bag) : Bag → Bag
  | [] => x :: next []
  | y :: ys =>
      if x.1 < y.1 then x :: next (y :: ys)
      else if x.1 = y.1 then (x.1, x.2 + y.2) :: next ys
      else y :: combineHead x next ys

def combine : Bag → Bag → Bag
  | [] => id
  | x :: xs => combineHead x (combine xs)

def shift (d a : ℕ) : Bag → Bag
  | [] => []
  | x :: xs =>
      if a ≤ x.1 ∧ (x.1 - a) % d = 0 then (x.1 - a,x.2) :: shift d a xs
      else shift d a xs

def step (d : ℕ) (current : Bag) : Row → Bag
  | [] => []
  | a :: row => combine (shift d a current) (step d current row)

def score (f : ℕ → ℕ) : Bag → ℕ
  | [] => 0
  | x :: xs => x.2 * f x.1 + score f xs

def zeroCost (u : ℕ) := if u = 0 then 1 else 0

def sweep : List Row → Bag → ℕ
  | [], b => score zeroCost b
  | row :: rows, b => sweep rows (step (divisor rows) b row)

def count (rows : List Row) (u : ℕ) := sweep rows [(u,1)]

theorem tiny : count [[0,1,1],[1,2],[0,1,2]] 3 = 6 := by decide +kernel

assert_kernel_only tiny
end TetraStereo.Clar.Flows
