import TetraStereo.Combinatorics.UniversalCellBoolTable

/-!
# Rational connectivity by an evaluated table

Construct each endpoint or edge test and evaluate it immediately,
retaining only its Boolean answer for propagation. For k cells, after
the two endpoint vectors and adjacency table, the remaining work is
2 k³ + 3 k² + 5 k + 8. Construction of the edge tests still includes
the work of quantifier elimination.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Work Cover

variable {α β : Type}

/-- Build the entries and their work totals together. -/
private def collectM (f : α → Meter β) : List α → Meter (List β)
  | [] => unitOp []
  | a::as => (f a).both (collectM f as) List.cons

private theorem collectM_out (f : α → Meter β) (as : List α) :
    (collectM f as).out = as.map fun a => (f a).out := by
  induction as <;> simp_all only [collectM,Meter.both,unitOp,List.map_cons,List.map_nil]

private theorem collectM_steps (f : α → Meter β) (as : List α) :
    (collectM f as).steps = cells as fun a => (f a).steps := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [collectM,Meter.both,ih,cells,List.map_cons,List.sum_cons]
    omega

variable [DecidableEq α] [DecidableEq β] (xs : List α) (cs : List (Formula (α ⊕ β)))
  (x y : α → Expr β) (r : β) (b : β → ℚ)

def connectCheckM : Meter Bool :=
  let seeds := collectM (fun c => (endpointFM x r c).next (checkM b)) cs
  let rows := collectM (fun c =>
    collectM (fun d => (edgeFM xs r d c).next (checkM b)) cs) cs
  let table := (seeds.both rows Prod.mk).both (countM cs) Prod.mk
  let reached := table.next fun z => boolReachM z.1.1 z.1.2 z.2
  let targets := collectM (fun c => (endpointFM y r c).next (checkM b)) cs
  (reached.both targets Prod.mk).next fun z => boolDotM z.1 z.2

def connectCheckCost :=
  let k := cs.length
  let vector (z : α → Expr β) :=
    cells cs fun c => endpointCost z c + formulaNodes (endpointF z r c) + 1
  let matrix := cells cs fun c => cells cs fun d =>
    edgeCost xs r d c + formulaNodes (edgeF xs r d c) + 1
  vector x + vector y + matrix + (2*k^3 + 3*k^2 + 5*k + 8)

@[simp] theorem connectCheckM_out :
    (connectCheckM xs cs x y r b).out = (connect xs cs x y r).check b := by
  rw [connect,← boolDotM_check,← boolReachM_check]
  simp only [connectCheckM,Meter.next,Meter.both,collectM_out,endpointFM_out,
    edgeFM_out,checkM_out,countM_out,List.map_map,Function.comp_def]

theorem connectCheckM_steps :
    (connectCheckM xs cs x y r b).steps = connectCheckCost xs cs x y r := by
  let p := cs.map fun c => (endpointF x r c).check b
  let rows := cs.map fun c => cs.map fun d => (edgeF xs r d c).check b
  have h : p.length = rows.length := by simp [p,rows]
  have square : ∀ row ∈ rows, row.length = p.length := by simp [p,rows]
  have h' : (boolReachM p rows cs.length).out.length =
      (cs.map fun c => (endpointF y r c).check b).length :=
    (boolReachM_length _ _ _ h).trans (by simp [p])
  simp only [connectCheckM,Meter.next,Meter.both,collectM_out,collectM_steps,
    endpointFM_out,endpointFM_steps,edgeFM_out,edgeFM_steps,checkM_out,checkM_steps,
    countM_out,countM_steps]
  rw [boolReachM_steps p rows cs.length h square,boolDotM_steps _ _ h',
    boolReachM_length _ _ _ h]
  simp only [p,List.length_map,loop,connectCheckCost]
  ring

assert_kernel_only connectCheckM_out
assert_kernel_only connectCheckM_steps

end TetraStereo.Combinatorics.Universal.Cell
