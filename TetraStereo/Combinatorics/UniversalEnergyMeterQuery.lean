import TetraStereo.Combinatorics.UniversalEnergyLift
import TetraStereo.Combinatorics.UniversalPotentialMeterBound

/-!
# Work for geometric energy comparisons and quantifier prefixes

Two copies of each input formula and energy expression are renamed,
one for the proposed centre and one for a competing placement. This
implementation constructs the squared distance even for a global
minimum. Inside each summand the square shares its two operands.
Quantifier construction fuses the two maps of variable names with
their folds. Each entry needs one local renaming and binding step.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open HexagonCage.Runtime Work Quantified
variable {α β : Type}

def featureNodes (fs : List (Expr α)) := (fs.map exprNodes).sum

def distanceM : List (Expr α) → Meter (Expr (Var α))
  | [] => unitOp 0
  | e::es =>
    ((renameEM center e).both (renameEM Sum.inl e) (· - ·)).both
      (distanceM es) fun t d => t*t+d

@[simp] theorem distanceM_out (fs : List (Expr α)) : (distanceM fs).out = distance fs := by
  induction fs <;> simp_all only [distanceM,distance,Meter.both,unitOp,renameEM_out]

theorem distanceM_steps (fs : List (Expr α)) :
    (distanceM fs).steps = 2 * featureNodes fs + 2 * fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    simp only [distanceM,Meter.both,renameEM_steps,ih,featureNodes,
      List.map_cons,List.sum_cons,List.length_cons]
    unfold featureNodes at ih
    omega

theorem featureNodes_rename (r : α → β) (fs : List (Expr α)) :
    featureNodes (fs.map (Expr.rename r)) = featureNodes fs := by
  simp [featureNodes,List.map_map,Function.comp_def,exprNodes_rename]

variable (s : System α) (q : Request)

def compareFM : Meter (Formula (Var α)) :=
  let dc := renameFM center s.domain
  let tc := renameFM center s.target
  let dy := renameFM Sum.inl s.domain
  let ty := renameFM Sum.inl s.target
  let a := renameEM center s.energy
  let b := renameEM Sum.inl s.energy
  let test := ((a.both b Prod.mk).both ty Prod.mk).both (distanceM s.features)
    fun z d => q.test d radius z.1.1 z.1.2 z.2
  dc.both (tc.both (dy.both test Formula.imp) Formula.and)
    fun d t => .and (.lt 0 radius) (.and d t)

def compareCost :=
  2 * (formulaNodes s.domain + formulaNodes s.target + exprNodes s.energy +
    featureNodes s.features + s.features.length) + 7

@[simp] theorem compareFM_out : (compareFM s q).out = compareF s q := by
  simp only [compareFM,Meter.both,renameFM_out,renameEM_out,distanceM_out,compareF]

theorem compareFM_steps : (compareFM s q).steps = compareCost s := by
  simp only [compareFM,Meter.both,renameFM_steps,renameEM_steps,distanceM_steps,compareCost]
  omega

def quantifyM (r : α → β) : List α → Quantified β → Meter (Quantified β)
  | [], f => unitOp f
  | x::xs, f => (quantifyM r xs f).localOp (Quantified.ex (r x))

@[simp] theorem quantifyM_out (r : α → β) (xs : List α) (f : Quantified β) :
    (quantifyM r xs f).out = exList (xs.map r) f := by
  induction xs <;> simp_all [quantifyM,exList,Meter.localOp,unitOp]

theorem quantifyM_steps (r : α → β) (xs : List α) (f : Quantified β) :
    (quantifyM r xs f).steps = xs.length + 1 := by
  induction xs <;> simp_all only [quantifyM,Meter.localOp,unitOp,List.length_cons,List.length_nil]

variable (xs : List α)

def queryM : Meter (Quantified (Var α)) :=
  (compareFM s q).next fun t =>
    (quantifyM Sum.inl xs (.not (.atom t))).next fun a =>
      (quantifyM center xs a.not).localOp (Quantified.ex (.inr (.inl ())))

@[simp] theorem queryM_out : (queryM s q xs).out = query s q xs := by
  simp only [queryM,Meter.next,Meter.localOp,compareFM_out,quantifyM_out,query,
    allList,exList,List.map_cons,List.map_map,List.foldr_cons]
  rfl

theorem queryM_steps :
    (queryM s q xs).steps = compareCost s + 2 * xs.length + 5 := by
  simp only [queryM,Meter.next,Meter.localOp,compareFM_steps,quantifyM_steps]
  omega

assert_kernel_only distanceM_steps
assert_kernel_only compareFM_steps
assert_kernel_only queryM_out
assert_kernel_only queryM_steps

end TetraStereo.Combinatorics.Universal.Energy
