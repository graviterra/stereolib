import TetraStereo.Combinatorics.UniversalSyntax
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Symbolic univariate arithmetic

Coefficients are polynomial expressions in the parameters, low degree
first. An empty list and any list of zero coefficients both represent
zero. Operations preserve that semantics without testing parameters.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial

abbrev UP (α : Type) := List (Expr α)

namespace UP

variable {α : Type}

noncomputable def spec (ρ : α → ℝ) : UP α → Polynomial ℝ
  | [] => 0
  | a :: p => C (a.eval ρ) + X * spec ρ p

def lead (p : UP α) : Expr α := p.getLast?.getD 0

def plus : UP α → UP α → UP α
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def scale (a : Expr α) (p : UP α) : UP α := p.map fun b => a*b

def minus (p q : UP α) := plus p (scale (-1) q)

def times : UP α → UP α → UP α
  | [], _ => []
  | a::p, q => plus (scale a q) (0::times p q)

def derivFrom : ℕ → UP α → UP α
  | _, [] => []
  | n, a::p => (Expr.rat n * a)::derivFrom (n+1) p

def deriv (p : UP α) := derivFrom 1 p.tail

def shift (k : ℕ) (p : UP α) : UP α := List.replicate k 0 ++ p

/-- One cancellation, multiplied once more by the divisor's top
coefficient so that the total multiplier is a square. -/
def cancel (n d : UP α) : UP α :=
  minus (scale (lead d * lead d) n.dropLast)
    (shift (n.length - d.length) (scale (lead d * lead n) d.dropLast))

def remAux : ℕ → UP α → UP α → UP α
  | 0, n, _ => n
  | k+1, n, d => if n.length < d.length then n else remAux k (cancel n d) d

def rem (n d : UP α) := remAux n.length n d

@[simp] theorem spec_nil (ρ : α → ℝ) : spec ρ [] = 0 := rfl

@[simp] theorem spec_cons (ρ : α → ℝ) (a : Expr α) (p : UP α) :
    spec ρ (a::p) = C (a.eval ρ) + X * spec ρ p := rfl

theorem spec_plus (ρ : α → ℝ) (p q : UP α) :
    spec ρ (plus p q) = spec ρ p + spec ρ q := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons b q =>
      rw [plus,spec_cons,Expr.eval_add,map_add,ih,spec_cons,spec_cons]
      ring

theorem spec_scale (ρ : α → ℝ) (a : Expr α) (p : UP α) :
    spec ρ (scale a p) = C (a.eval ρ) * spec ρ p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    rw [show scale a (b::p) = (a*b)::scale a p by rfl,spec_cons,
      Expr.eval_mul,map_mul,ih,spec_cons]
    ring

theorem spec_minus (ρ : α → ℝ) (p q : UP α) :
    spec ρ (minus p q) = spec ρ p - spec ρ q := by
  simp [minus,spec_plus,spec_scale,sub_eq_add_neg]

theorem spec_times (ρ : α → ℝ) (p q : UP α) :
    spec ρ (times p q) = spec ρ p * spec ρ q := by
  induction p with
  | nil => simp [times]
  | cons a p ih =>
    simp [times,spec_plus,spec_scale,ih]
    ring

theorem spec_shift (ρ : α → ℝ) (k : ℕ) (p : UP α) :
    spec ρ (shift k p) = X ^ k * spec ρ p := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [show shift (k+1) p = 0::shift k p by simp [shift,List.replicate_succ]]
    simp [ih,pow_succ']
    ring

assert_kernel_only spec_plus
assert_kernel_only spec_minus
assert_kernel_only spec_times
assert_kernel_only spec_scale
assert_kernel_only spec_shift

end UP
end TetraStereo.Combinatorics.Universal
