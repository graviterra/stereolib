import TetraStereo.Combinatorics.UniversalSpinShiftWords
import TetraStereo.Combinatorics.UniversalSpinSquareKernel

/-!
# Joint energy and spin moments from exchange words

Two word steps prepend a square. The all-ones ordered exchange is
total spin squared, including the diagonal terms. Both squares act
on the same suffix, so subtraction retains every mixed word.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Equiv LinearMap Binary Lattice.Network
open TetraStereo.Combinatorics.Universal

variable {I α : Type} [Fintype I] [LinearOrder I]
    (J : I → I → Expr α) (E s : Expr α)

private def squareStep (f : Perm I → Expr α) (g : Perm I) : Expr α :=
  wordStep J E (wordStep J E f) g

private theorem squareStep_eval (f : Perm I → Expr α) (g : Perm I) (ρ : α → ℝ)
    (T : Module.End ℂ (Space I))
    (h : ∀ p, ((f p).eval ρ : ℂ) = trace ℂ (Space I) (action I p * T)) :
    ((squareStep J E f g).eval ρ : ℂ) =
      let A := shift (H (fun i j => (J i j).eval ρ)) (E.eval ρ)
      trace ℂ (Space I) (action I g * (A * (A * T))) :=
  wordStep_eval J E _ g ρ _ (fun p => wordStep_eval J E f p ρ T h)

private def jointStep (f : Perm I → Expr α) (g : Perm I) : Expr α :=
  -(squareStep J E f g) - squareStep (fun _ _ => 1) s f g

private theorem jointStep_eval (f : Perm I → Expr α) (g : Perm I) (ρ : α → ℝ)
    (T : Module.End ℂ (Space I))
    (h : ∀ p, ((f p).eval ρ : ℂ) = trace ℂ (Space I) (action I p * T)) :
    ((jointStep J E s f g).eval ρ : ℂ) = trace ℂ (Space I) (action I g *
      (reject (shift (H (fun i j => (J i j).eval ρ)) (E.eval ρ))
        (shift (HalfSpin.casimir (basis I)) (s.eval ρ)) * T)) := by
  have spin : H (fun _ _ : I => (1 : Expr α).eval ρ) = HalfSpin.casimir (basis I) := by
    simp [H, HalfSpin.casimir_eq]
  rw [jointStep, Expr.eval_sub, Expr.eval_neg, Complex.ofReal_sub, Complex.ofReal_neg,
    squareStep_eval J E f g ρ T h, squareStep_eval (fun _ _ => 1) s f g ρ T h]
  simp only [spin, reject, sub_mul, neg_mul, mul_sub, mul_neg, map_sub, map_neg, mul_assoc]

/-- Each iteration prepends the negative sum of two squares to a word. -/
def jointWord : ℕ → Perm I → Expr α
  | 0, g => .rat (fixedStrings g)
  | k+1, g => jointStep J E s (jointWord k) g

theorem jointWord_eval (k : ℕ) (g : Perm I) (ρ : α → ℝ) :
    ((jointWord J E s k g).eval ρ : ℂ) = trace ℂ (Space I)
      (action I g * (reject (shift (H (fun i j => (J i j).eval ρ)) (E.eval ρ))
        (shift (HalfSpin.casimir (basis I)) (s.eval ρ))) ^ k) := by
  induction k generalizing g with
  | zero =>
    rw [jointWord, pow_zero, mul_one, ← fixedStrings_trace]
    simp
  | succ k ih =>
    rw [jointWord, pow_succ']
    exact jointStep_eval J E s _ g ρ _ ih

assert_kernel_only jointWord_eval

end TetraStereo.Combinatorics.SpinReturn.Positive
