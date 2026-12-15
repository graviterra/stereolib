import TetraStereo.Combinatorics.UniversalSyntax
import TetraStereo.Combinatorics.UniversalSign
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Vertical polynomial sign charts

The variable `none` is the last coordinate. A tower lists, for each
atomic comparison, the derivatives of its difference from the highest
formal degree down through the difference itself. No root ordering,
division by a leading coefficient or nondegeneracy test is used.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

variable {α : Type}

def above (x : α → ℝ) (t : ℝ) : Option α → ℝ
  | none => t
  | some i => x i

@[simp] theorem above_none (x : α → ℝ) (t : ℝ) : above x t none = t := rfl
@[simp] theorem above_some (x : α → ℝ) (t : ℝ) (i : α) : above x t (some i) = x i := rfl

@[simp] theorem above_eta (z : Option α → ℝ) : above (z ∘ some) (z none) = z := by
  funext i
  cases i <;> rfl

noncomputable def signs (es : List (Expr (Option α))) (z : Option α → ℝ) : List ℤ :=
  es.map (fun e => sign (e.eval z))

theorem signs_eq_iff {es : List (Expr (Option α))} {z w : Option α → ℝ} :
    signs es z = signs es w ↔ ∀ e ∈ es, sign (e.eval z) = sign (e.eval w) := by
  simp only [signs,List.map_inj_left]

def degree : Expr (Option α) → ℕ
  | .var none => 1
  | .var (some _) | .rat _ => 0
  | .add a b | .sub a b => max (degree a) (degree b)
  | .mul a b => degree a + degree b

/-- In the product rule skip the zero term when a factor is constant
in the vertical variable. This keeps the formal degree decreasing. -/
def diff : Expr (Option α) → Expr (Option α)
  | .var none => 1
  | .var (some _) | .rat _ => 0
  | .add a b => .add (diff a) (diff b)
  | .sub a b => .sub (diff a) (diff b)
  | .mul a b =>
    if degree a = 0 then .mul a (diff b)
    else if degree b = 0 then .mul (diff a) b
    else .add (.mul (diff a) b) (.mul a (diff b))

def derivatives : ℕ → Expr (Option α) → List (Expr (Option α))
  | 0, e => [e]
  | n+1, e => derivatives n (diff e) ++ [e]

def tower : Formula (Option α) → List (Expr (Option α))
  | .top | .bot => []
  | .lt a b | .le a b | .eq a b => derivatives (degree (.sub a b)) (.sub a b)
  | .and f g | .or f g => tower f ++ tower g
  | .not f => tower f

theorem continuous_above :
    Continuous (fun p : (α → ℝ) × ℝ => above p.1 p.2) := by
  apply continuous_pi
  rintro (_ | i)
  · exact continuous_snd
  exact (continuous_apply i).comp continuous_fst

theorem continuous_chart (e : Expr (Option α)) :
    Continuous (fun p : (α → ℝ) × ℝ => e.eval (above p.1 p.2)) := by
  induction e with
  | var i => exact (continuous_apply i).comp continuous_above
  | rat => exact continuous_const
  | add _ _ l r => exact l.add r
  | sub _ _ l r => exact l.sub r
  | mul _ _ l r => exact l.mul r

assert_kernel_only signs_eq_iff
assert_kernel_only continuous_chart

end TetraStereo.Combinatorics.Universal.Cell
