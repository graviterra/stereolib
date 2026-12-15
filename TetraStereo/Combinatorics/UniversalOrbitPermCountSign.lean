import TetraStereo.Combinatorics.UniversalOrbitPermCountSignCuts
import TetraStereo.Combinatorics.UniversalOrbitPermMirror
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignSolve

/-!
# Arithmetic cost of solving for a continuous marked sign

The eager solver retains the successful cut with lowest list index.
Its cost includes every joint test, even those following a success.
The coordinate copies, both instances of the chiral domain and both
comparison formulas are shared between tests. The right-hand inversion
reuses the direct comparison. Quantifier elimination is charged on
each full expanded input by the instance-specific work function.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror

open HexagonCage.Runtime Work UniversalStereo

variable {α I : Type}

section Search
variable (g : Formula α) (d r : Formula (α ⊕ α)) (q : Formula α)

def bothF : Formula (α ⊕ α) := (g.rename Sum.inl).and (g.rename Sum.inr)

def bothFM : Meter (Formula (α ⊕ α)) :=
  (renameFM Sum.inl g).both (renameFM Sum.inr g) Formula.and

theorem bothFM_out : (bothFM g).out = bothF g := by
  simp only [bothFM,Meter.both,renameFM_out,bothF]

theorem bothFM_steps : (bothFM g).steps = formulaNodes g + formulaNodes g + 1 := by
  simp only [bothFM,Meter.both,renameFM_steps]

variable [DecidableEq α]

def adjudicateM (ys : List (α ⊕ α)) (b : Formula (α ⊕ α)) :=
  (((renameFM Sum.inl q).both (renameFM Sum.inr q) (fun left right =>
    (b.imp ((d.imp (agreeF left right)).and (r.imp (agreeF left right.not)))).not)).next
      (decideSatM ys)).localOp Bool.not

variable (xs : List α)

def adjudicateCost :=
  formulaNodes q + formulaNodes q + 1 +
    work (copies xs) (conditionF (bothF g) d r q).not + 1 + 1

theorem adjudicateM_out :
    (adjudicateM d r q (copies xs) (bothF g)).out = verifyCut xs g d r q := by
  simp only [adjudicateM,Meter.localOp,Meter.next,Meter.both,renameFM_out,decideSatM_out,
    verifyCut,bothF,conditionF]

theorem adjudicateM_steps :
    (adjudicateM d r q (copies xs) (bothF g)).steps = adjudicateCost g d r q xs := by
  simp only [adjudicateM,Meter.localOp,Meter.next,Meter.both,renameFM_steps,renameFM_out,
    decideSatM_steps,adjudicateCost,conditionF]

def solveCutsM :=
  ((copiesM xs).both (bothFM g) Prod.mk).next fun p =>
    (cutsM xs g).next fun qs =>
      HexagonCage.Runtime.first qs fun z => adjudicateM d r z p.1 p.2

def solveCutsCost :=
  copiesCost xs.length + (formulaNodes g + formulaNodes g + 1) + 1 +
    (cutsCost xs g + cells (cuts xs g) (fun z => adjudicateCost g d r z xs) + 1) + 1

theorem solveCutsM_out :
    (solveCutsM g d r xs).out = solveCuts xs g d r := by
  simp only [solveCutsM,Meter.next,Meter.both,copiesM_out,bothFM_out,cutsM_out,
    HexagonCage.Runtime.first,adjudicateM_out,solveCuts]

theorem solveCutsM_steps :
    (solveCutsM g d r xs).steps = solveCutsCost g d r xs := by
  simp only [solveCutsM,Meter.next,Meter.both,copiesM_out,copiesM_steps,bothFM_out,bothFM_steps,
    cutsM_out,cutsM_steps,HexagonCage.Runtime.first,adjudicateM_steps,solveCutsCost]

assert_kernel_only bothFM_out
assert_kernel_only bothFM_steps
assert_kernel_only adjudicateM_out
assert_kernel_only adjudicateM_steps
assert_kernel_only solveCutsM_out
assert_kernel_only solveCutsM_steps
end Search

variable [DecidableEq I] (atoms : List I) (m : Marking I) (φ : Formula (XYZ I))

def directAndMirrorM :=
  (compareFM atoms m false).next fun d =>
    (substFM (fun i => unitOp (invertRight i)) d).localOp (Prod.mk d)

theorem directAndMirrorM_out :
    (directAndMirrorM atoms m).out = (compareF atoms m false,mirrorF atoms m) := by
  simp only [directAndMirrorM,Meter.next,Meter.localOp,compareFM_out,substFM_out,unitOp,mirrorF]

theorem directAndMirrorM_steps :
    (directAndMirrorM atoms m).steps = mirrorCost atoms m + 1 := by
  simp only [directAndMirrorM,Meter.next,Meter.localOp,compareFM_out,compareFM_steps,mirrorCost]
  rw [substFM_steps (fee := 0) (fun _ => rfl)]
  simp only [Nat.mul_zero,Nat.add_zero]
  omega

def solveM :=
  ((stereoVarsM atoms).both (directAndMirrorM atoms m) Prod.mk).next fun p =>
    (((selfFM p.2.2).localOp Formula.not).localOp φ.and).next fun g =>
      solveCutsM g p.2.1 p.2.2 p.1

def solveCost :=
  let r := mirrorF atoms m
  let d := compareF atoms m false
  1 + atoms.length * 11 + (mirrorCost atoms m + 1) + 1 +
    (formulaNodes r + 1 + 1 + solveCutsCost (locusF atoms m φ) d r (coordinates atoms) + 1) + 1

@[simp] theorem solveM_out : (solveM atoms m φ).out = solve atoms m φ := by
  simp only [solveM,Meter.next,Meter.both,Meter.localOp,stereoVarsM_out,directAndMirrorM_out,
    selfFM_out,solveCutsM_out,solve,locusF]

theorem solveM_steps : (solveM atoms m φ).steps = solveCost atoms m φ := by
  simp only [solveM,Meter.next,Meter.both,Meter.localOp,stereoVarsM_out,stereoVarsM_steps,
    directAndMirrorM_out,directAndMirrorM_steps,selfFM_out,selfFM_steps,solveCutsM_steps,
    solveCost,locusF]

theorem solveM_spec [Fintype I] (full : ∀ i, i ∈ atoms) :
    ((solveM atoms m φ).out.isSome = true ↔
      ∃ f, Pseudoscalar m (locus m (domain φ)) f ∧ ∀ x ∈ locus m (domain φ), f x ≠ 0) ∧
    (∀ q, (solveM atoms m φ).out = some q →
      Pseudoscalar m (locus m (domain φ)) (paint q) ∧ ∀ x, paint q x = 1 ∨ paint q x = -1) ∧
    (solveM atoms m φ).steps = solveCost atoms m φ := by
  rw [solveM_out]
  exact ⟨solve_iff full m φ,fun _ h => solve_some full m φ h,solveM_steps ..⟩

assert_kernel_only directAndMirrorM_out
assert_kernel_only directAndMirrorM_steps
assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only solveM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
