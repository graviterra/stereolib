import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.UniversalShapeFour

/-!
# Exact arithmetic RAM costs for the shape presentations

One fixed-size leaf emits one scalar expression, either a squared
distance or an oriented determinant. The implementation fuses tuple
enumeration with expression generation. Each concatenation pays for
copying the inner cells. The full presentation also reads and branches
on the optional first atom. These costs cover feature construction,
without the subsequent energy comparisons or quantifier elimination.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
open UniversalStereo (Coord shape shape4 pairSquare anchoredVolume)

variable {I : Type} (atoms : List I)

private def squareRowsM (f : I → I → Expr (Coord I)) :=
  concatMap atoms fun i => emit atoms fun j => unitOp (f i j)

private theorem squareRowsM_out (f : I → I → Expr (Coord I)) :
    (squareRowsM atoms f).out = (atoms.product atoms).map fun p => f p.1 p.2 := by
  simp [squareRowsM,concatMap,emit,unitOp,List.product,List.map_flatMap,Function.comp_def]

private theorem product_length {A B : Type} (s : List A) (t : List B) :
    (s.product t).length = s.length * t.length := List.length_product s t

private theorem squareRowsM_length (f : I → I → Expr (Coord I)) :
    (squareRowsM atoms f).out.length = atoms.length * atoms.length := by
  rw [squareRowsM_out,List.length_map,product_length]

private theorem squareRowsM_steps (f : I → I → Expr (Coord I)) :
    (squareRowsM atoms f).steps = loop atoms.length (loop atoms.length 1 + atoms.length) := by
  simp only [squareRowsM,concatMap,emit,unitOp,List.length_map,cells_const]

private def volumesM :=
  (unitOp atoms.head?).next fun
    | none => unitOp []
    | some a => concatMap atoms fun i => squareRowsM atoms (anchoredVolume a i)

private theorem volumesM_out :
    (volumesM atoms).out = match atoms with
    | [] => []
    | a :: _ => (atoms.product (atoms.product atoms)).map fun t =>
        anchoredVolume a t.1 t.2.1 t.2.2 := by
  cases atoms with
  | nil => rfl
  | cons a l =>
    change ((a::l).flatMap fun i => (squareRowsM (a::l) (anchoredVolume a i)).out) = _
    simp only [squareRowsM_out,List.product,List.map_flatMap,List.map_map,Function.comp_def]

private theorem volumesM_steps :
    (volumesM atoms).steps = 1 + loop atoms.length
      (loop atoms.length (loop atoms.length 1 + atoms.length) + atoms.length * atoms.length) + 1 := by
  cases atoms with
  | nil => rfl
  | cons a l =>
    simp only [volumesM,Meter.next,unitOp,List.head?_cons,concatMap,squareRowsM_steps,
      squareRowsM_length,cells_const]

def shapeM : Meter (List (Expr (Coord I))) :=
  append (squareRowsM atoms pairSquare) (volumesM atoms)

def shapeCost (n : ℕ) := 4*n^3 + 6*n^2 + 4*n + 5

@[simp] theorem shapeM_out : (shapeM atoms).out = shape atoms := by
  unfold shapeM append shape
  simp only [squareRowsM_out,volumesM_out]
  cases atoms <;> rfl

theorem shapeM_steps : (shapeM atoms).steps = shapeCost atoms.length := by
  simp only [shapeM,append,squareRowsM_steps,volumesM_steps,squareRowsM_length,shapeCost,loop]
  ring

theorem length_shape : (shape atoms).length = atoms.length^2 + atoms.length^3 := by
  cases atoms <;> simp [shape,product_length]
  ring

variable (a b c : I)

def shape4M : Meter (List (Expr (Coord I))) :=
  concatMap atoms fun i => emit (List.finRange 4) fun
    | 0 => unitOp (pairSquare i a)
    | 1 => unitOp (pairSquare i b)
    | 2 => unitOp (pairSquare i c)
    | _ => unitOp (anchoredVolume a b c i)

def shape4Cost (n : ℕ) := 14*n + 1

@[simp] theorem shape4M_out : (shape4M atoms a b c).out = shape4 atoms a b c := rfl

theorem shape4M_steps : (shape4M atoms a b c).steps = shape4Cost atoms.length := by
  change cells atoms (fun _ => 9 + 4) = _
  rw [cells_const]
  unfold shape4Cost loop
  ring

assert_kernel_only shapeM_out
assert_kernel_only shapeM_steps
assert_kernel_only length_shape
assert_kernel_only shape4M_out
assert_kernel_only shape4M_steps

end TetraStereo.Combinatorics.Universal.Work
