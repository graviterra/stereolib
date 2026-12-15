import TetraStereo.Combinatorics.UniversalOrbitPermCost
import TetraStereo.Combinatorics.UniversalOrbitGeometry
import TetraStereo.Combinatorics.UniversalChoiceCostSurvey
import TetraStereo.Combinatorics.UniversalShapeMeter

/-!
# Cost of marked shape and mirror comparisons

Retain the actual swap words when filtering candidates. On the right
side of every comparison, visit every variable occurrence and apply
its entire word by recursion. The compiler never presumes a constant
time oracle for the action of a generated permutation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit

open HexagonCage.Runtime Work UniversalStereo

variable {I : Type}

private theorem constant_cells {A : Type} {xs : List A} {f : A → ℕ} {k : ℕ}
    (h : ∀ x ∈ xs, f x = k) : cells xs f = loop xs.length k := by
  rw [← cells_const xs k]
  unfold cells
  congr 2
  exact List.map_congr_left fun x hx => congrArg Nat.succ (h x hx)

variable (atoms : List I) (m : Marking I) (reflect : Bool)

def featuresM := (unitOp reflect).next fun b =>
  if b then distancesM atoms else shapeM atoms

def featuresCost (n : ℕ) (b : Bool) := 1 + (if b then distancesCost n else shapeCost n) + 1

theorem featuresM_out : (featuresM atoms reflect).out = features atoms reflect := by
  cases reflect <;> simp [featuresM,features,Meter.next,unitOp]

theorem featuresM_steps :
    (featuresM atoms reflect).steps = featuresCost atoms.length reflect := by
  cases reflect <;> simp [featuresM,featuresCost,Meter.next,unitOp,distancesM_steps,shapeM_steps]

variable [DecidableEq I]

def acceptedM := (wordsM atoms).next fun ws =>
  HexagonCage.Runtime.select ws (preservesM atoms m)

def acceptedCost (n : ℕ) := wordsCost n + loop n.factorial (preservesCost n) + 1

theorem acceptedM_depth {w : SwapWord I} (h : w ∈ (acceptedM atoms m).out) :
    w.length = atoms.length :=
  wordsM_depth (List.mem_filter.mp h).1

theorem acceptedM_steps : (acceptedM atoms m).steps = acceptedCost atoms.length := by
  simp only [acceptedM,Meter.next,HexagonCage.Runtime.select,acceptedCost,wordsM_steps]
  congr 2
  rw [← wordsM_length]
  exact constant_cells fun _ hw => preservesM_steps atoms m (wordsM_depth hw)

theorem acceptedM_out :
    (acceptedM atoms m).out.map (fun w => (asPermM w).out) = perms atoms m := by
  simp only [acceptedM,Meter.next,HexagonCage.Runtime.select,preservesM_out,perms,
    ← wordsM_out,List.filter_map,Function.comp_def]

theorem acceptedM_length : (acceptedM atoms m).out.length = (perms atoms m).length := by
  rw [← acceptedM_out,List.length_map]

variable (w : SwapWord I)

def rightM : Expr (XYZ I) → Meter (Expr (XYZ I ⊕ XYZ I))
  | .var i => (evalSwapM i.1 w).localOp fun j => .var (.inr (j,i.2))
  | .rat q => unitOp (.rat q)
  | .add a b => (rightM a).both (rightM b) Expr.add
  | .sub a b => (rightM a).both (rightM b) Expr.sub
  | .mul a b => (rightM a).both (rightM b) Expr.mul

theorem rightM_out (e : Expr (XYZ I)) :
    (rightM w e).out = e.rename (fun k => .inr ((asPermM w).out k.1,k.2)) := by
  induction e <;> simp_all only [rightM,Expr.rename,Meter.localOp,evalSwapM_out,unitOp,Meter.both]

theorem rightM_steps (e : Expr (XYZ I)) :
    (rightM w e).steps = exprNodes e + (Join.varsE e).length * applyCost w.length := by
  induction e <;> simp_all only [rightM,Meter.localOp,evalSwapM_steps,unitOp,Meter.both,
    exprNodes,Join.varsE,List.length_append,List.length_cons,List.length_nil,
    Nat.add_mul,Nat.zero_mul,Nat.one_mul] <;> omega

variable (es : List (Expr (XYZ I)))

def alignFM :=
  Work.foldM .top Formula.and
    (fun e => (renameEM Sum.inl e).both (rightM w e) Formula.eq) es

def alignCost (n : ℕ) :=
  cells es fun e => exprNodes e + (exprNodes e + (Join.varsE e).length * applyCost n) + 1

theorem alignFM_out : (alignFM w es).out = alignF es (asPermM w).out := by
  simp only [alignFM,foldM_out,Meter.both,renameEM_out,rightM_out,alignF,Formula.all]

theorem alignFM_steps : (alignFM w es).steps = alignCost es w.length := by
  simp only [alignFM,foldM_steps,Meter.both,renameEM_steps,rightM_steps,alignCost]

def compareFM :=
  ((acceptedM atoms m).both (featuresM atoms reflect) Prod.mk).next fun p =>
    Work.foldM .bot Formula.or (fun u => alignFM u p.2) p.1

def compareCost :=
  let n := atoms.length
  acceptedCost n + featuresCost n reflect + 1 +
    loop (perms atoms m).length (alignCost (features atoms reflect) n) + 1

@[simp] theorem compareFM_out : (compareFM atoms m reflect).out = compareF atoms m reflect := by
  simp only [compareFM,Meter.next,Meter.both,featuresM_out,foldM_out,alignFM_out,
    compareF,Formula.any,← acceptedM_out,List.foldr_map]

theorem compareFM_steps : (compareFM atoms m reflect).steps = compareCost atoms m reflect := by
  simp only [compareFM,Meter.next,Meter.both,featuresM_out,featuresM_steps,acceptedM_steps,
    foldM_steps,alignFM_steps,compareCost,← acceptedM_length]
  congr 2
  exact constant_cells fun u hu => congrArg (alignCost (features atoms reflect))
    (acceptedM_depth atoms m hu)

def mirrorFM := (compareFM atoms m false).next (substFM (fun i => unitOp (invertRight i)))

def mirrorCost := compareCost atoms m false + formulaNodes (compareF atoms m false) + 1

@[simp] theorem mirrorFM_out : (mirrorFM atoms m).out = mirrorF atoms m := by
  simp only [mirrorFM,Meter.next,compareFM_out,substFM_out,unitOp,mirrorF]

theorem mirrorFM_steps : (mirrorFM atoms m).steps = mirrorCost atoms m := by
  simp only [mirrorFM,Meter.next,compareFM_steps,compareFM_out,mirrorCost]
  rw [substFM_steps (fee := 0) (fun _ => rfl)]
  simp only [Nat.mul_zero,Nat.add_zero]

assert_kernel_only featuresM_out
assert_kernel_only featuresM_steps
assert_kernel_only acceptedM_depth
assert_kernel_only acceptedM_steps
assert_kernel_only acceptedM_out
assert_kernel_only acceptedM_length
assert_kernel_only rightM_out
assert_kernel_only rightM_steps
assert_kernel_only alignFM_out
assert_kernel_only alignFM_steps
assert_kernel_only compareFM_out
assert_kernel_only compareFM_steps
assert_kernel_only mirrorFM_out
assert_kernel_only mirrorFM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit
