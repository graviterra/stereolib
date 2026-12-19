import TetraStereo.Combinatorics.UniversalSpinShift
import TetraStereo.Combinatorics.UniversalQuantified
import Mathlib.Data.Finset.Sort

/-!
# Polynomial expressions for shifted exchange moments

Enumerate fixed binary strings at order zero. A step prepends either the
scalar shift or one of the terms of the ordered exchange sum. This works
also when the initial expression already encodes a different operator.
The site order supplies a computable order for adding syntax trees.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Equiv LinearMap Binary Lattice.Network
open TetraStereo.Combinatorics.Universal

variable {α I : Type} [Fintype I] [LinearOrder I]

private def addAll (f : I → Expr α) : Expr α :=
  (Finset.univ.sort (· ≤ ·)).foldr (fun i t => f i + t) 0

private theorem addAll_eval (f : I → Expr α) (ρ : α → ℝ) :
    (addAll f).eval ρ = ∑ i, (f i).eval ρ := by
  have fold (l : List I) :
      (l.foldr (fun i t => f i + t) (0 : Expr α)).eval ρ =
      (l.map fun i => (f i).eval ρ).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.foldr_cons, Expr.eval_add, ih, List.map_cons, List.sum_cons]
  rw [addAll, fold, ← List.sum_toFinset _ (Finset.univ.sort_nodup _),
    Finset.sort_toFinset]

/-- Count fixed product states, including both orientations. -/
def fixedStrings (g : Perm I) : ℕ :=
  Fintype.card {x : I → Bool // x ∘ (g⁻¹ : Perm I) = x}

theorem fixedStrings_trace (g : Perm I) :
    (fixedStrings g : ℂ) = trace ℂ (Space I) (action I g) := by
  have eq : fixedStrings g = Fintype.card Bool ^ cycles g := by
    rw [fixedStrings, ← Nat.card_eq_fintype_card, Nat.card_congr (cycleEquiv (D := Bool) g),
      Nat.card_fun, Nat.card_eq_fintype_card]
    rfl
  rw [eq, Nat.cast_pow, site_trace (basis I) g _ (act I g)]

private def correction (i j : I) : Expr α := .rat (if i = j then 1/4 else -(1/4))

omit [Fintype I] in
private theorem correction_eval (i j : I) (ρ : α → ℝ) :
    ((correction i j).eval ρ : ℂ) = (if i = j then 1/4 else -(1/4)) := by
  by_cases h : i = j <;> simp [correction, h]

variable (J : I → I → Expr α) (E : Expr α)

/-- Extend the twisted trace of an operator by one power on its left. -/
def wordStep (f : Perm I → Expr α) (g : Perm I) : Expr α :=
  E * f g -
    (addAll fun i => addAll fun j => J i j * .rat (1/2) * f (g * swap i j)) -
    (addAll fun i => addAll fun j => J i j * correction i j * f g)

theorem wordStep_eval (f : Perm I → Expr α) (g : Perm I) (ρ : α → ℝ)
    (T : Module.End ℂ (Space I))
    (h : ∀ p, ((f p).eval ρ : ℂ) = trace ℂ (Space I) (action I p * T)) :
    ((wordStep J E f g).eval ρ : ℂ) = trace ℂ (Space I)
      (action I g * (shift (H (fun i j => (J i j).eval ρ)) (E.eval ρ) * T)) := by
  let W := bonds (fun i j => (J i j).eval ρ)
  calc
    _ = (E.eval ρ : ℂ) * trace ℂ (Space I) (action I g * T) -
        ∑ k, W.w k * trace ℂ (Space I) (action I (g * W.p k) * T) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← sub_sub]
      simp only [wordStep, addAll_eval, Expr.eval_sub, Expr.eval_mul,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, correction_eval, h,
        W, bonds, HalfSpin.exchangeWeight, HalfSpin.word, mul_one]
      simp
    _ = _ := by
      rw [shift, hsum]
      simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, mul_smul_comm,
        smul_mul_assoc, one_mul, map_sub, map_smul, map_sum, smul_eq_mul, map_mul, W,
        mul_assoc]

/-- A syntax tree over the variables of the input couplings and energy. -/
def wordMoment : ℕ → Perm I → Expr α
  | 0, g => .rat (fixedStrings g)
  | k+1, g => wordStep J E (wordMoment k) g

theorem wordMoment_eval (k : ℕ) (g : Perm I) (ρ : α → ℝ) :
    ((wordMoment J E k g).eval ρ : ℂ) = trace ℂ (Space I)
      (action I g * shift (H (fun i j => (J i j).eval ρ)) (E.eval ρ) ^ k) := by
  induction k generalizing g with
  | zero =>
    rw [wordMoment, pow_zero, mul_one, ← fixedStrings_trace]
    simp
  | succ k ih =>
    rw [wordMoment, pow_succ']
    exact wordStep_eval J E _ g ρ _ ih

assert_kernel_only fixedStrings_trace
assert_kernel_only wordStep_eval
assert_kernel_only wordMoment_eval

end TetraStereo.Combinatorics.SpinReturn.Positive
