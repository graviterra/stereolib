import TetraStereo.Combinatorics.UniversalCellCoverMeterStep
import TetraStereo.Combinatorics.UniversalCellMotion

/-!
# Work of the complete parametric path compiler

Labels and references are RAM words. A filtered coordinate list is
scanned once at a level and shared among its subproblems. Subtype
proofs carry no computational data. No charges from a second pass over
the formulas are included here. A later evaluation or elimination is
separately measured on the entire expanded syntax.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open HexagonCage.Runtime Work Cover

variable {α β : Type} [DecidableEq α] [DecidableEq β] (r : β)

def remainingM (j : α) (js : List α) : Meter (List (Other j)) :=
  ⟨remaining j js, cells js (fun _ => 1)⟩

def descendM : ℕ → {ι : Type} → [DecidableEq ι] → List ι →
    Formula (ι ⊕ β) → Meter (List (Formula (ι ⊕ β)))
  | 0, _, _, _, d => unitOp [d]
  | _+1, _, _, [], d => unitOp [d]
  | n+1, _, _, j::js, d =>
    (remainingM j js).next fun rest => expandCellsM r j d (descendM n rest)

def descendCost : ℕ → {ι : Type} → [DecidableEq ι] → List ι →
    Formula (ι ⊕ β) → ℕ
  | 0, _, _, _, _ => 1
  | _+1, _, _, [], _ => 1
  | n+1, _, _, j::js, d =>
    let rest := remaining j js
    loop js.length 1 + expandCost r j d (descend r n rest) (descendCost n rest) + 1

variable (xs : List α) (f : Formula (α ⊕ β))

@[simp] theorem descendM_out (n : ℕ) :
    (descendM r n xs f).out = descend r n xs f := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons j js =>
      rw [descendM,descend,Meter.next]
      exact expandCellsM_out _ _ _ _ _ (ih (remaining j js))

theorem descendM_steps (n : ℕ) :
    (descendM r n xs f).steps = descendCost r n xs f := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons j js =>
      rw [descendM,descendCost,Meter.next]
      simp only [remainingM,cells_const]
      rw [expandCellsM_steps r j f _ (descend r n (remaining j js))
        (descendCost r n (remaining j js)) (fun u => descendM_out _ _ _ _) (ih (remaining j js))]

def coverM := (countM xs).next fun n => descendM r n xs f
def coverCost := xs.length + 1 + descendCost r xs.length xs f + 1

@[simp] theorem coverM_out : (coverM r xs f).out = cover r xs f := by
  simp only [coverM,Meter.next,countM_out,descendM_out,cover]

theorem coverM_steps : (coverM r xs f).steps = coverCost r xs f := by
  simp only [coverM,Meter.next,countM_steps,countM_out,descendM_steps,coverCost]

variable (x y : α → Expr β)

def motionM := (coverM r xs f).next fun cs => connectM xs cs x y r
def motionCost := coverCost r xs f + connectCost xs (cover r xs f) x y r + 1

@[simp] theorem motionM_out : (motionM r xs f x y).out = motion xs f x y r := by
  simp only [motionM,Meter.next,coverM_out,connectM_out,motion]

theorem motionM_steps : (motionM r xs f x y).steps = motionCost r xs f x y := by
  simp only [motionM,Meter.next,coverM_out,coverM_steps,connectM_steps,motionCost]

theorem motionM_spec [Fintype α] (full : ∀ i, i ∈ xs) :
    let m := motionM r xs f x y
    (∀ b : β → ℝ, m.out.Holds b ↔ JoinedIn (Energy.ComponentCount.fibre f b)
      (fun i => (x i).eval b) (fun i => (y i).eval b)) ∧ m.steps = motionCost r xs f x y := by
  simp only [motionM_out,motionM_steps,motion_iff _ _ _ _ _ full,and_self,iff_self,
    implies_true]

assert_kernel_only descendM_out
assert_kernel_only descendM_steps
assert_kernel_only coverM_out
assert_kernel_only coverM_steps
assert_kernel_only motionM_spec
end TetraStereo.Combinatorics.Universal.Cell
