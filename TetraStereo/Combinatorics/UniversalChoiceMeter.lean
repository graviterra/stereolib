import TetraStereo.Combinatorics.UniversalChoiceBuild
import TetraStereo.Combinatorics.UniversalChoiceLineMeter

/-!
# Work of constructing and verifying a joint algebraic witness

Each selected coordinate pays for removing its name from the elimination
list, projecting, scalar selection, root encoding and decoding, and
pinning into the current formula. Verification fuses tag projection
and comparison in one traversal and checks all decoded pins jointly.
Charges are arithmetic RAM steps with constant-time label comparison.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open HexagonCage.Runtime Work Cell

variable {α : Type}

def pinM (i : α) (c : RootCode) : Meter (Formula α) :=
  (decodeRootM c).next (renameFM (fun _ => i))

def pinCost (c : RootCode) := decodeCost c + formulaNodes (decodeRoot c) + 1

@[simp] theorem pinM_out (i : α) (c : RootCode) : (pinM i c).out = pin i c := by
  simp only [pinM,Meter.next,decodeRootM_out,renameFM_out,pin]

theorem pinM_steps (i : α) (c : RootCode) : (pinM i c).steps = pinCost c := by
  simp only [pinM,Meter.next,decodeRootM_out,(decodeRootM_spec c).2,renameFM_steps,pinCost]

def bindingsM (r : Record α) :=
  Work.foldM .top Formula.and (fun a => pinM a.1 a.2) r

def bindingsCost (r : Record α) := cells r (fun a => pinCost a.2)

@[simp] theorem bindingsM_out (r : Record α) : (bindingsM r).out = bindings r := by
  simp only [bindingsM,foldM_out,pinM_out,bindings,Formula.all]

theorem bindingsM_steps (r : Record α) : (bindingsM r).steps = bindingsCost r := by
  simp only [bindingsM,foldM_steps,pinM_steps,bindingsCost]

variable [DecidableEq α]

def tagsM : List α → Record α → Meter Bool
  | [], [] => unitOp true
  | [], _::_ | _::_, [] => unitOp false
  | i::is, a::r => (tagsM is r).localOp (decide (a.1 = i) && ·)

@[simp] theorem tagsM_out (xs : List α) (r : Record α) :
    (tagsM xs r).out = decide (r.map Prod.fst = xs) := by
  induction xs generalizing r with
  | nil => cases r <;> simp [tagsM,unitOp]
  | cons i is ih => cases r <;> simp [tagsM,unitOp,Meter.localOp,ih]

theorem tagsM_steps (xs : List α) (r : Record α) :
    (tagsM xs r).steps = min xs.length r.length + 1 := by
  induction xs generalizing r with
  | nil => cases r <;> simp [tagsM,unitOp]
  | cons i is ih => cases r <;> simp [tagsM,unitOp,Meter.localOp,ih,Nat.succ_min_succ]

def verifyM (xs : List α) (f : Formula α) (r : Record α) :=
  (tagsM xs r).and (((bindingsM r).localOp f.and).next (decideSatM xs))

def verifyCost (xs : List α) (f : Formula α) (r : Record α) :=
  min xs.length r.length + 1 + (bindingsCost r + 1 + work xs (f.and (bindings r)) + 1) + 1

@[simp] theorem verifyM_out (xs : List α) (f : Formula α) (r : Record α) :
    (verifyM xs f r).out = verify xs f r := by
  simp only [verifyM,Meter.and,Meter.both,Meter.localOp,Meter.next,tagsM_out,bindingsM_out,
    decideSatM_out,verify]

theorem verifyM_steps (xs : List α) (f : Formula α) (r : Record α) :
    (verifyM xs f r).steps = verifyCost xs f r := by
  simp only [verifyM,Meter.and,Meter.both,Meter.localOp,Meter.next,tagsM_steps,bindingsM_out,
    bindingsM_steps,decideSatM_steps,verifyCost]

def sliceM (xs : List α) (i : α) (f : Formula α) :=
  ((HexagonCage.Runtime.select xs fun j => unitOp (j != i)).next
    fun ys => projectM ys f).next (renameFM (fun _ => ()))

def sliceCost (xs : List α) (i : α) (f : Formula α) :=
  loop xs.length 1 + stages (others xs i) f + 1 + formulaNodes (project (others xs i) f) + 1

@[simp] theorem sliceM_out (xs : List α) (i : α) (f : Formula α) :
    (sliceM xs i f).out = slice xs i f := by
  simp only [sliceM,HexagonCage.Runtime.select,unitOp,Meter.next,projectM_out,renameFM_out,
    slice,others]

theorem sliceM_steps (xs : List α) (i : α) (f : Formula α) :
    (sliceM xs i f).steps = sliceCost xs i f := by
  simp only [sliceM,HexagonCage.Runtime.select,unitOp,cells_const,Meter.next,projectM_out,
    projectM_steps,renameFM_steps,sliceCost,others]

def collectM (xs : List α) : List α → Formula α → Meter (Record α)
  | [], _ => unitOp []
  | i::is, f =>
    ((sliceM xs i f).next pickCodeM).next fun c =>
      ((pinM i c).localOp f.and).next fun g =>
        (collectM xs is g).localOp ((i,c)::·)

def collectCost (xs : List α) : List α → Formula α → ℕ
  | [], _ => 1
  | i::is, f =>
    let q := slice xs i f
    let c := pickCode q
    sliceCost xs i f + pickCodeCost q + 1 +
      (pinCost c + 1 + (collectCost xs is (f.and (pin i c)) + 1) + 1) + 1

@[simp] theorem collectM_out (xs is : List α) (f : Formula α) :
    (collectM xs is f).out = collect pickCode xs is f := by
  induction is generalizing f <;>
    simp_all only [collectM,collect,unitOp,Meter.localOp,Meter.next,sliceM_out,pickCodeM_out,
      pinM_out]

theorem collectM_steps (xs is : List α) (f : Formula α) :
    (collectM xs is f).steps = collectCost xs is f := by
  induction is generalizing f <;>
    simp_all only [collectM,collectCost,unitOp,Meter.localOp,Meter.next,sliceM_out,sliceM_steps,
      pickCodeM_out,pickCodeM_steps,pinM_out,pinM_steps]

def produceM (xs : List α) (f : Formula α) : Meter (Option (Record α)) :=
  (decideSatM xs f).next fun b =>
    if b then (collectM xs xs f).localOp some else unitOp none

def produceCost (xs : List α) (f : Formula α) :=
  work xs f + (if decideSat xs f then collectCost xs xs f + 1 else 1) + 1

@[simp] theorem produceM_out (xs : List α) (f : Formula α) :
    (produceM xs f).out = produce pickCode xs f := by
  simp only [produceM,Meter.next,decideSatM_out,produce]
  split <;> simp only [Meter.localOp,collectM_out,unitOp]

theorem produceM_steps (xs : List α) (f : Formula α) :
    (produceM xs f).steps = produceCost xs f := by
  simp only [produceM,Meter.next,decideSatM_out,decideSatM_steps,produceCost]
  split <;> simp only [Meter.localOp,collectM_steps,unitOp]

assert_kernel_only bindingsM_out
assert_kernel_only bindingsM_steps
assert_kernel_only tagsM_out
assert_kernel_only tagsM_steps
assert_kernel_only verifyM_out
assert_kernel_only verifyM_steps
assert_kernel_only sliceM_out
assert_kernel_only sliceM_steps
assert_kernel_only collectM_out
assert_kernel_only collectM_steps
assert_kernel_only produceM_out
assert_kernel_only produceM_steps

end TetraStereo.Combinatorics.Universal.Choice
