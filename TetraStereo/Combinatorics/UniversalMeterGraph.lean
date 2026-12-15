import TetraStereo.Combinatorics.UniversalMeterCarbon
import TetraStereo.Combinatorics.UniversalHybrid
import TetraStereo.Combinatorics.HexagonRuntimeDegree

/-!
# Compiling a full graph and testing the optional fast path

Every atom contributes fifteen coordinates, even in the uncapped case.
The carbon compiler scans edge pairs including projected segment tests.
The shell compiler repeats vacancy scans at every syntactic occurrence.
The optional cage path is preceded by a full symmetry test and never
constructs the general formula itself.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
variable {α : Type}
open HexagonCage UniversalShell

variable {I : Type}

def coordsM (i : I) : Meter (List (Coord I)) :=
  ((emit (List.finRange 4) (fun k => unitOp (some k))).localOp (none::·)).next fun tags =>
    concatMap tags fun k => emit (List.finRange 3) fun j => unitOp (i,k,j)

def graphVarsM (atoms : List I) := concatMap atoms coordsM

@[simp] theorem graphVarsM_out (atoms : List I) :
    (graphVarsM atoms).out = graphVars atoms := rfl

theorem coordsM_size (i : I) : (coordsM i).out.length = 15 := rfl
theorem coordsM_steps (i : I) : (coordsM i).steps = 67 := rfl

def graphVarsCost (m : ℕ) := 1 + m*83

theorem graphVarsM_steps (atoms : List I) :
    (graphVarsM atoms).steps = graphVarsCost atoms.length := by
  simp only [graphVarsM,concatMap,coordsM_steps,coordsM_size,cells_const]
  rfl

theorem graphVars_length (atoms : List I) : (graphVars atoms).length = 15*atoms.length := by
  induction atoms with
  | nil => rfl
  | cons i atoms ih =>
    rw [← graphVarsM_out] at ih ⊢
    simp only [graphVarsM,concatMap,List.flatMap_cons,List.length_append,coordsM_size,
      List.length_cons] at ih ⊢
    rw [ih]
    ring

variable (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
  (atoms : List I) (hands : List (Hand I)) (capped : Bool)

def vacantM (i : I) (k : Fin 4) :=
  allListM atoms fun j => unitOp (Formula.not (same (siteVec j) (sum3 (siteVec i) (rayVec i k))))

def unitsM :=
  allListM atoms fun i => allListM (List.finRange 4) fun k =>
    unitOp (Formula.eq (sq3 (rayVec i k)) 1)

def anglesM :=
  allListM atoms fun i => allListM (List.finRange 4) fun k => allListM (List.finRange 4) fun l =>
    unitOp (guardTest (k ≠ l) (tetra3 (rayVec i k) (rayVec i l)))

def presentM :=
  allListM atoms fun i => allListM atoms fun j =>
    (anyListM (List.finRange 4) fun k => unitOp (same (diff (siteVec j) (siteVec i)) (rayVec i k)))
      |>.localOp fun h => Formula.imp (.eq (sq3 (diff (siteVec j) (siteVec i))) 1) h

def ccM :=
  allListM atoms fun i => allListM atoms fun j =>
    unitOp (guardTest (i ≠ j) (guardTest (¬ G i j) (.lt 23716 (ccExpr (siteVec i) (siteVec j)))))

def chM :=
  allListM atoms fun i => allListM (List.finRange 4) fun k =>
    (vacantM atoms i k).both (allListM atoms fun j =>
      unitOp (guardTest (i ≠ j) (.lt 30361 (chExpr (siteVec i) (rayVec i k) (siteVec j)))))
      Formula.imp

def hhM :=
  allListM atoms fun i => allListM (List.finRange 4) fun k =>
    (vacantM atoms i k).both (allListM atoms fun j => allListM (List.finRange 4) fun l =>
      (vacantM atoms j l).localOp fun h =>
        Formula.imp h (guardTest (i ≠ j) (.lt 33856
          (hhExpr (siteVec i) (rayVec i k) (siteVec j) (rayVec j l))))) Formula.imp

def shellM :=
  (unitsM atoms).both
    ((anglesM atoms).both
      ((presentM atoms).both
        ((ccM G atoms).both ((chM atoms).both (hhM atoms) Formula.and) Formula.and)
        Formula.and)
      Formula.and)
    Formula.and

theorem shellM_out : (shellM G atoms).out = UniversalShell.compile G atoms siteVec rayVec := rfl

def shellCost (m : ℕ) :=
  let v := loop m 1
  let units := loop m (loop 4 1)
  let angles := loop m (loop 4 (loop 4 1))
  let present := loop m (loop m (loop 4 1 + 1))
  let cc := loop m v
  let ch := loop m (loop 4 (v + v + 1))
  let hh := loop m (loop 4 (v + loop m (loop 4 (v+1)) + 1))
  units + (angles + (present + (cc + (ch + hh + 1) + 1) + 1) + 1) + 1

theorem shellM_steps : (shellM G atoms).steps = shellCost atoms.length := by
  simp only [shellM,unitsM,anglesM,presentM,ccM,chM,hhM,vacantM,allListM,anyListM,
    Meter.localOp,Meter.both,unitOp,cells_const]
  rfl

def graphFormulaM : Meter (Formula (Coord I)) :=
  (carbonM G atoms hands).next fun a =>
    if capped then (shellM G atoms).localOp (Formula.and a) else unitOp a

@[simp] theorem graphFormulaM_out :
    (graphFormulaM G atoms hands capped).out = graphFormula G atoms hands capped := by
  cases capped <;> rfl

def graphFormulaCost (m h : ℕ) (capped : Bool) :=
  carbonCost m h + (if capped then shellCost m else 0) + 2

theorem graphFormulaM_bound :
    (graphFormulaM G atoms hands capped).steps ≤ graphFormulaCost atoms.length hands.length capped := by
  have h := carbonM_bound G atoms hands
  cases capped <;>
    simp only [graphFormulaM,Meter.next,Bool.false_eq_true,if_false,if_true,unitOp,
      Meter.localOp,shellM_steps,graphFormulaCost] <;> omega

variable [Fintype I]

def symmetryM := every I fun i => every I fun j => unitOp (decide (G i j → G j i))

def fastM := (symmetryM G).next fun b =>
  if b then runM G atoms hands capped else unitOp none

omit [DecidableEq I] in
theorem symmetryM_out : (symmetryM G).out = true ↔ ∀ i j, G i j → G j i := by
  simp only [symmetryM,every,unitOp,decide_eq_true_eq]

omit [DecidableEq I] in
theorem symmetryM_steps :
    (symmetryM G).steps = loop (Fintype.card I) (loop (Fintype.card I) 1) := by
  simp only [symmetryM,every,unitOp,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

@[simp] theorem fastM_out : (fastM G atoms hands capped).out = fast G atoms hands capped := by
  simp only [fastM,Meter.next,symmetryM_out,fast]
  split
  · exact runM_out _ _ _ _
  · rfl

def fastCost (n m h f : ℕ) (capped : Bool) :=
  loop n (loop n 1) + (setupCost n m +
    (if capped then capCost n h else overhead n h + 2^f*perWord n h)) + 1

theorem fastM_bound :
    (fastM G atoms hands capped).steps ≤
      fastCost (Fintype.card I) atoms.length hands.length (freeCount G atoms) capped := by
  simp only [fastM,Meter.next,symmetryM_steps,fastCost]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add_left (runM_bound _ _ _ _) _) _
  · simp only [unitOp,setupCost]
    omega

theorem graphFormulaCost_eq (m h : ℕ) (b : Bool) :
    graphFormulaCost m h b = 2*h + 114*m^4 + 26*m^2 + 10*m + 15 +
      (if b then 32*m^3 + 93*m^2 + 92*m + 11 else 0) := by
  cases b <;> simp only [graphFormulaCost,shellCost,carbonCost,edgeBudget,start,
    Budget.branch,Budget.scan,pairCost,loop,Bool.false_eq_true,if_true,if_false] <;> ring

assert_kernel_only graphFormulaCost_eq
assert_kernel_only graphVarsM_out
assert_kernel_only graphVarsM_steps
assert_kernel_only graphVars_length
assert_kernel_only shellM_out
assert_kernel_only shellM_steps
assert_kernel_only graphFormulaM_out
assert_kernel_only graphFormulaM_bound
assert_kernel_only fastM_out
assert_kernel_only fastM_bound

end TetraStereo.Combinatorics.Universal.Work
