import TetraStereo.Combinatorics.UniversalOrbitTensorRectangles
import TetraStereo.Combinatorics.UniversalOrbitTensorSizeMeter
import TetraStereo.Combinatorics.UniversalOrbitTensorSizePick
import TetraStereo.Combinatorics.UniversalOrbitTensorSizeProjection

/-! # Cost of exact continuation minimization on an arithmetic RAM -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Energy.Scale
variable {α β B : Type}

open HexagonCage.Runtime Work Cell Cardinal
variable [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β)
  (E : Formula (α ⊕ α)) (R : Formula (α ⊕ β)) (f : Formula α)

def stepM (i : α) (g : Formula α) :=
  ((fibreM xs i E g).next fun F => (unitOp (Expr.var i)).next (pickFM i F)).localOp g.and

def stepCost (i : α) (g : Formula α) :=
  fibreCost xs i E g + (1 + pickCost i (fibre xs i E g) (.var i) + 1) + 1 + 1

@[simp] theorem stepM_out (i : α) (g : Formula α) :
    (stepM xs E i g).out = step xs E i g := by
  simp only [stepM,Meter.localOp,Meter.next,unitOp,pickFM_out,fibreM_out,step]

theorem stepM_steps (i : α) (g : Formula α) :
    (stepM xs E i g).steps = stepCost xs E i g := by
  simp only [stepM,Meter.localOp,Meter.next,unitOp,pickFM_steps,fibreM_out,fibreM_steps,stepCost]

def chooseM : List α → Formula α → Meter (Formula α)
  | [],g => unitOp g
  | i::is,g => (stepM xs E i g).next (chooseM is)

def chooseCost : List α → Formula α → ℕ
  | [],_ => 1
  | i::is,g => stepCost xs E i g + chooseCost is (step xs E i g) + 1

@[simp] theorem chooseM_out (is : List α) (g : Formula α) :
    (chooseM xs E is g).out = chooseAll (step xs E) is g := by
  induction is generalizing g with
  | nil => rfl
  | cons i is ih => simp only [chooseM,Meter.next,stepM_out,ih,chooseAll]

theorem chooseM_steps (is : List α) (g : Formula α) :
    (chooseM xs E is g).steps = chooseCost xs E is g := by
  induction is generalizing g with
  | nil => rfl
  | cons i is ih => simp only [chooseM,Meter.next,stepM_out,stepM_steps,ih,chooseCost]

def leadersM :=
  (equivalentM xs ys R).next fun g => chooseM xs g xs f

def leadersCost := equivalentCost xs ys R + chooseCost xs (equivalent xs ys R) xs f + 1

@[simp] theorem leadersM_out : (leadersM xs ys R f).out = leaders xs ys R f := by
  simp only [leadersM,Meter.next,equivalentM_out,chooseM_out,leaders]

theorem leadersM_steps : (leadersM xs ys R f).steps = leadersCost xs ys R f := by
  simp only [leadersM,Meter.next,equivalentM_out,equivalentM_steps,chooseM_steps,leadersCost]

def messagesM := (leadersM xs ys R f).next (sizeM xs)
def messagesCost := leadersCost xs ys R f + sizeCost xs (leaders xs ys R f) + 1

@[simp] theorem messagesM_out : (messagesM xs ys R f).out = messages xs ys R f := by
  simp only [messagesM,Meter.next,leadersM_out,sizeM_out,messages]

theorem messagesM_steps : (messagesM xs ys R f).steps = messagesCost xs ys R f := by
  simp only [messagesM,Meter.next,leadersM_out,leadersM_steps,sizeM_steps,messagesCost]

theorem messagesM_spec [Fintype α] (full : ∀ i, i ∈ xs) (right : ∀ j, j ∈ ys) :
    (#(future R '' domain f) = match (messagesM xs ys R f).out with
      | some n => (n : Cardinal)
      | none => 𝔠) ∧ (messagesM xs ys R f).steps = messagesCost xs ys R f :=
  ⟨by rw [messagesM_out]; exact messages_spec R f full right,messagesM_steps ..⟩

assert_kernel_only stepM_out
assert_kernel_only stepM_steps
assert_kernel_only chooseM_out
assert_kernel_only chooseM_steps
assert_kernel_only leadersM_out
assert_kernel_only leadersM_steps
assert_kernel_only messagesM_out
assert_kernel_only messagesM_steps
assert_kernel_only messagesM_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
