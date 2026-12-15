import TetraStereo.Combinatorics.UniversalOrbitRecords
import TetraStereo.Combinatorics.UniversalChoiceCostSurvey

/-!
# Arithmetic RAM cost of quotienting an algebraic record list

The doubled coordinate list and comparison formula are shared. Each
actual comparison constructs both sets of pins and decides the joint
test. The eager scan covers exactly the surviving suffix. A unit
surcharge identifies the number of comparison calls independently
of their arithmetic costs.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit

open HexagonCage.Runtime Work

variable {α : Type}

def copiesM (xs : List α) : Meter (List (α ⊕ α)) :=
  append (emit xs fun x => unitOp (.inl x)) (emit xs fun x => unitOp (.inr x))

def copiesCost (n : ℕ) := loop n 1 + loop n 1 + n + 1

@[simp] theorem copiesM_out (xs : List α) : (copiesM xs).out = copies xs := rfl

theorem copiesM_steps (xs : List α) : (copiesM xs).steps = copiesCost xs.length := by
  simp only [copiesM,append,emit,unitOp,cells_const,List.length_map,copiesCost]

section Pair
variable (R : Formula (α ⊕ α)) (r s : Record α)

def pinsM :=
  ((bindingsM r).next (renameFM Sum.inl)).both
    (((bindingsM s).next (renameFM Sum.inr)).localOp (·.and R)) Formula.and

def pinsCost (r s : Record α) :=
  bindingsCost r + formulaNodes (bindings r) + 1 +
    (bindingsCost s + formulaNodes (bindings s) + 1 + 1) + 1

@[simp] theorem pinsM_out : (pinsM R r s).out = pins R r s := by
  simp only [pinsM,Meter.next,Meter.both,Meter.localOp,bindingsM_out,renameFM_out,pins]

theorem pinsM_steps : (pinsM R r s).steps = pinsCost r s := by
  simp only [pinsM,Meter.next,Meter.both,Meter.localOp,bindingsM_out,bindingsM_steps,
    renameFM_steps,pinsCost]

variable [DecidableEq α]

def pairTestM (ys : List (α ⊕ α)) := (pinsM R r s).next (decideSatM ys)

def pairTestCost (xs : List α) := pinsCost r s + work (copies xs) (pins R r s) + 1

@[simp] theorem pairTestM_out (xs : List α) :
    (pairTestM R r s (copies xs)).out = pairTest xs R r s := by
  simp only [pairTestM,Meter.next,pinsM_out,decideSatM_out,pairTest]

theorem pairTestM_steps (xs : List α) :
    (pairTestM R r s (copies xs)).steps = pairTestCost R r s xs := by
  simp only [pairTestM,Meter.next,pinsM_out,pinsM_steps,decideSatM_steps,pairTestCost]
end Pair

def trimM (test : α → α → Meter Bool) : List α → Meter (List α)
  | [] => unitOp []
  | r::rs =>
    (trimM test rs).next fun tail =>
      (forAny tail (test r)).localOp fun hit => if hit then tail else r::tail

def trimCost (test : α → α → Bool) (fee : α → α → ℕ) : List α → ℕ
  | [] => 1
  | r::rs => trimCost test fee rs + (cells (trim test rs) (fee r) + 1) + 1

def comparisons (test : α → α → Bool) : List α → ℕ
  | [] => 0
  | _::rs => comparisons test rs + (trim test rs).length

variable (t : α → α → Meter Bool) (rs : List α)

@[simp] theorem trimM_out :
    (trimM t rs).out = trim (fun r s => (t r s).out) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [trimM,Meter.next,Meter.localOp,forAny,ih,trim]

theorem trimM_steps :
    (trimM t rs).steps =
      trimCost (fun r s => (t r s).out) (fun r s => (t r s).steps) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [trimM,Meter.next,Meter.localOp,forAny,ih,trimM_out,trimCost]

private theorem addFee (xs : List α) (fee : α → ℕ) :
    cells xs (fun x => fee x + 1) = cells xs fee + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cells,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem comparison_calls :
    (trimM (fun a b => (t a b).localOp id) rs).steps =
      (trimM t rs).steps + comparisons (fun a b => (t a b).out) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [trimM_steps,Meter.localOp,id,trimCost,comparisons,addFee] at *
    omega

theorem trim_length (test : α → α → Bool) : (trim test rs).length ≤ rs.length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [trim]
    split <;> simp only [List.length_cons] <;> omega

theorem comparisons_le (test : α → α → Bool) :
    2 * comparisons test rs + rs.length ≤ rs.length ^ 2 := by
  induction rs with
  | nil => simp [comparisons]
  | cons r rs ih =>
    have le := trim_length rs test
    rw [comparisons,List.length_cons,show (rs.length + 1)^2 =
      rs.length^2 + 2*rs.length + 1 by ring]
    omega

assert_kernel_only copiesM_out
assert_kernel_only copiesM_steps
assert_kernel_only pinsM_out
assert_kernel_only pinsM_steps
assert_kernel_only pairTestM_out
assert_kernel_only pairTestM_steps
assert_kernel_only trimM_out
assert_kernel_only trimM_steps
assert_kernel_only comparison_calls
assert_kernel_only trim_length
assert_kernel_only comparisons_le

end TetraStereo.Combinatorics.Universal.Choice.Orbit
