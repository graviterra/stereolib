import TetraStereo.Combinatorics.UniversalChoiceCostPath

/-! # Arithmetic work for the full list of component candidates

The program visits every piece, including unsatisfiable pieces. In
addition to elimination, a surviving sample pays for the complete
coordinate extraction. A single traversal filters and stores results.
-/

namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonCage.Runtime Work Cell Energy.Scale
variable {α : Type}

def freezeM (i : α) (c : Formula (α ⊕ Unit)) :=
  (renameFM Sum.swap c).next (endpointFM (fun _ : Unit => (0 : Expr α)) i)

def freezeCost (c : Formula (α ⊕ Unit)) :=
  formulaNodes c + endpointCost (fun _ : Unit => (0 : Expr α)) (c.rename Sum.swap) + 1

@[simp] theorem freezeM_out (i : α) (c : Formula (α ⊕ Unit)) :
    (freezeM i c).out = freeze i c := by
  simp only [freezeM,Meter.next,renameFM_out,endpointFM_out,freeze]

theorem freezeM_steps (i : α) (c : Formula (α ⊕ Unit)) :
    (freezeM i c).steps = freezeCost c := by
  simp only [freezeM,Meter.next,renameFM_out,renameFM_steps,endpointFM_steps,freezeCost]

variable [DecidableEq α] (xs : List α) (f : Formula α)

def piecesM : Meter (List (Formula α)) :=
  match xs with
  | [] => unitOp [f]
  | i :: _ =>
    ((renameFM Sum.inl f).next (coverM () xs)).next fun cs => emit cs (freezeM i)

def piecesCost :=
  match xs with
  | [] => 1
  | _ :: _ => formulaNodes f + coverCost () xs (f.rename Sum.inl) + 1 +
      cells (cover () xs (f.rename Sum.inl)) freezeCost + 1

@[simp] theorem piecesM_out : (piecesM xs f).out = pieces xs f := by
  cases xs <;> simp only [piecesM,unitOp,Meter.next,emit,renameFM_out,coverM_out,
    freezeM_out,pieces]

theorem piecesM_steps : (piecesM xs f).steps = piecesCost xs f := by
  cases xs <;> simp only [piecesM,unitOp,Meter.next,emit,renameFM_steps,renameFM_out,
    coverM_steps,coverM_out,freezeM_steps,piecesCost]

def samplePiecesM : List (Formula α) → Meter (List (Record α))
  | [] => unitOp []
  | g :: gs => (produceM xs g).both (samplePiecesM gs) fun choice rs =>
      match choice with
      | none => rs
      | some r => r :: rs

@[simp] theorem samplePiecesM_out (gs : List (Formula α)) :
    (samplePiecesM xs gs).out = gs.filterMap (extract xs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [samplePiecesM,Meter.both,produceM_out,ih,List.filterMap_cons,extract]
    cases produce pickCode xs g <;> rfl

theorem samplePiecesM_steps (gs : List (Formula α)) :
    (samplePiecesM xs gs).steps = cells gs (produceCost xs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [samplePiecesM,Meter.both,produceM_steps,ih,cells,List.map_cons,List.sum_cons]
    omega

def samplesM := (piecesM xs f).next (samplePiecesM xs)
def samplesCost := piecesCost xs f + cells (pieces xs f) (produceCost xs) + 1

@[simp] theorem samplesM_out : (samplesM xs f).out = samples xs f := by
  simp only [samplesM,Meter.next,piecesM_out,samplePiecesM_out,samples]

theorem samplesM_steps : (samplesM xs f).steps = samplesCost xs f := by
  simp only [samplesM,Meter.next,piecesM_out,piecesM_steps,samplePiecesM_steps,samplesCost]

assert_kernel_only freezeM_out
assert_kernel_only freezeM_steps
assert_kernel_only piecesM_out
assert_kernel_only piecesM_steps
assert_kernel_only samplePiecesM_out
assert_kernel_only samplePiecesM_steps
assert_kernel_only samplesM_out
assert_kernel_only samplesM_steps

end TetraStereo.Combinatorics.Universal.Choice
