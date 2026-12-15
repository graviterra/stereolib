import TetraStereo.Combinatorics.UniversalOrbitGeometrySignCuts
import TetraStereo.Combinatorics.UniversalOrbitPermCountTrim

/-!
# Generating every component sign in one pass over the census

Compute each component formula exactly once. To add a component,
emit each previous cut twice, once unchanged and once disjoined with
the new component. This preserves the sublist order used by the
solver. Formula references are shared. Subsequent renamings and
real elimination still pay for each occurrence they traverse.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror

open HexagonCage.Runtime Work

variable {α : Type} [DecidableEq α] (xs : List α) (g : Formula α)

def expandM : List (Record α) → Meter (List (Formula α))
  | [] => unitOp [.bot]
  | r::rs =>
    ((blockM xs g r).both (expandM rs) Prod.mk).next fun p =>
      concatMap p.2 fun q => unitOp [q,p.1.or q]

theorem expandM_out (rs : List (Record α)) :
    (expandM xs g rs).out = rs.sublists.map (fun us => Formula.any us (block xs g)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [expandM,Meter.next,Meter.both,concatMap,unitOp,blockM_out,ih,
      List.sublists_cons,List.bind_eq_flatMap,List.flatMap_map,List.map_flatMap,
      List.map_cons,List.map_nil]
    rfl

theorem expandM_length (rs : List (Record α)) :
    (expandM xs g rs).out.length = 2^rs.length := by
  simp only [expandM_out,List.length_map,List.length_sublists]

def expandCost (rs : List (Record α)) :=
  cells rs (blockCost xs g) + 2*rs.length + 4 * (2^rs.length - 1)

theorem expandM_steps (rs : List (Record α)) :
    (expandM xs g rs).steps = expandCost xs g rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have pos : 0 < 2^rs.length := Nat.pow_pos (by decide)
    simp only [expandM,Meter.next,Meter.both,concatMap,unitOp,blockM_steps,ih,
      List.length_cons,List.length_nil,cells_const,expandM_length,loop]
    simp only [expandCost,cells,List.length_cons,List.map_cons,List.sum_cons,pow_succ]
    omega

def cutsM := (censusM xs g).next (expandM xs g)

def cutsCost := censusCost xs g + expandCost xs g (census xs g) + 1

@[simp] theorem cutsM_out : (cutsM xs g).out = cuts xs g := by
  simp only [cutsM,Meter.next,censusM_out,expandM_out,cuts]

theorem cutsM_steps : (cutsM xs g).steps = cutsCost xs g := by
  simp only [cutsM,Meter.next,censusM_out,censusM_steps,expandM_steps,cutsCost]

assert_kernel_only expandM_out
assert_kernel_only expandM_length
assert_kernel_only expandM_steps
assert_kernel_only cutsM_out
assert_kernel_only cutsM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
