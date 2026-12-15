import TetraStereo.Combinatorics.UniversalEnergyMeterQuery

/-!
# Exact work for the energy decision from a potential and coordinate formulas

Inputs are the supplied hard and target formulas, algebraic potential,
feature polynomials, request and complete list of input names. Setup
includes potential compilation, lifting and renaming all inputs, gate
enumeration, construction of both placements and their comparison,
and creation of both quantifier prefixes. Evaluation adds one control
step and the instance-dependent cost of running that exact query.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open HexagonCage.Runtime Work Quantified

variable {α : Type} (D T : Formula α) (p : Potential α) (fs : List (Expr α))

def liftM : Meter (System (α ⊕ p.Aux)) :=
  let domain := (renameFM Sum.inl D).both p.finiteGraphM Formula.and
  let target := renameFM Sum.inl T
  let features := emit fs (renameEM Sum.inl)
  (domain.both target Prod.mk).both (p.finiteOutputM.both features Prod.mk)
    fun a b => ⟨a.1,a.2,b.1,b.2⟩

@[simp] theorem liftM_out : (liftM D T p fs).out = lift D T p fs := by
  simp only [liftM,lift,Meter.both,renameFM_out,renameEM_out,
    Potential.finiteGraphM_out,Potential.finiteOutputM_out,emit]

theorem feature_cells :
    cells fs exprNodes = featureNodes fs + fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    simp only [cells,featureNodes,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem liftM_steps : (liftM D T p fs).steps =
    formulaNodes D + formulaNodes T + p.buildCost + formulaNodes p.graph +
    featureNodes fs + fs.length + 7 := by
  simp only [liftM,Meter.both,renameFM_steps,renameEM_steps,
    Potential.finiteGraphM_steps,Potential.finiteOutputM_steps,emit,feature_cells]
  omega

theorem compareCost_lift : compareCost (lift D T p fs) =
    2 * (formulaNodes D + formulaNodes T + formulaNodes p.graph +
      featureNodes fs + fs.length) + 11 := by
  simp only [compareCost,lift,formulaNodes,formulaNodes_rename,exprNodes_rename,
    Potential.finiteGraph,Potential.finiteOutput,Potential.output,Potential.wire,exprNodes,
    featureNodes_rename,List.length_map]
  omega

variable (q : Request) (xs : List α)

def namesM : Meter (List (α ⊕ p.Aux)) :=
  append (emit xs fun i => unitOp (Sum.inl i))
    (p.finiteAuxM.next fun ys => emit ys fun i => unitOp (Sum.inr i))

@[simp] theorem namesM_out : (namesM p xs).out = names p xs := by
  simp only [namesM,append,emit,Meter.next,unitOp,Potential.finiteAuxM_out,names]

theorem namesM_steps : (namesM p xs).steps = 3 * xs.length + 6 * p.size + 8 := by
  simp only [namesM,append,emit,Meter.next,unitOp,cells_const,Potential.finiteAuxM_out,
    Potential.finiteAuxM_steps,List.length_map,List.length_finRange,loop]
  omega

@[simp] theorem names_length : (names p xs).length = xs.length + p.size := by
  simp [names]

def problemM : Meter (Quantified (Var (α ⊕ p.Aux))) :=
  ((liftM D T p fs).both (namesM p xs) Prod.mk).next fun z => queryM z.1 q z.2

def setupCost :=
  3 * (formulaNodes D + formulaNodes T + formulaNodes p.graph + featureNodes fs +
    fs.length) + p.buildCost + 5 * xs.length + 8 * p.size + 33

theorem problemM_steps : (problemM D T p fs q xs).steps = setupCost D T p fs xs := by
  simp only [problemM,Meter.next,Meter.both,liftM_out,namesM_out,liftM_steps,namesM_steps,
    queryM_steps,compareCost_lift,names_length,setupCost]
  omega

theorem setupCost_bound : setupCost D T p fs xs ≤
    3 * (formulaNodes D + formulaNodes T + featureNodes fs + fs.length) +
    56 * p.inputSize + 5 * xs.length + 33 := by
  have h := p.build_bound 0
  have k := p.size_le
  unfold setupCost Potential.graph
  omega

@[simp] theorem problemM_out : (problemM D T p fs q xs).out = problem D T p fs q xs := by
  simp only [problemM,Meter.next,Meter.both,liftM_out,namesM_out,queryM_out,problem]

variable [DecidableEq α]

def evaluateM := (problemM D T p fs q xs).next Quantified.runM

def totalCost := setupCost D T p fs xs + (problem D T p fs q xs).runCost + 1

@[simp] theorem evaluateM_out :
    (evaluateM D T p fs q xs).out = (problem D T p fs q xs).run := by
  simp only [evaluateM,Meter.next,problemM_out,runM_out]

theorem evaluateM_steps :
    (evaluateM D T p fs q xs).steps = totalCost D T p fs q xs := by
  simp only [evaluateM,Meter.next,problemM_out,problemM_steps,totalCost]
  rw [(runM_spec _).2]

theorem evaluateM_spec (full : ∀ i, i ∈ xs) :
    ((evaluateM D T p fs q xs).out = true ↔
      Criterion (allowed D p) (fun x => T.Holds x) p.val (delta fs) q) ∧
    (evaluateM D T p fs q xs).steps = totalCost D T p fs q xs :=
  ⟨by rw [evaluateM_out,problem_iff _ _ _ _ _ _ full],evaluateM_steps _ _ _ _ _ _⟩

assert_kernel_only liftM_out
assert_kernel_only liftM_steps
assert_kernel_only namesM_out
assert_kernel_only namesM_steps
assert_kernel_only problemM_out
assert_kernel_only problemM_steps
assert_kernel_only setupCost_bound
assert_kernel_only evaluateM_out
assert_kernel_only evaluateM_steps
assert_kernel_only evaluateM_spec

end TetraStereo.Combinatorics.Universal.Energy
