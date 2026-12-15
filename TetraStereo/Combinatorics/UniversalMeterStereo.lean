import TetraStereo.Combinatorics.UniversalMeterCarbon
import TetraStereo.Combinatorics.UniversalMeterDecide
import TetraStereo.Combinatorics.UniversalStereoDecide

/-!
# Cost of mixed stereochemical queries

The atom loop emits exactly three scalar names per atom. Distinctness
scans all atom pairs. Among the seven local templates, segment disjointness
also traverses three coordinates for each vector equality and all nine
projected minors. All other templates have fixed straight-line size.
The final costs retain the actual formula-dependent real elimination
or rational evaluation term. These are arithmetic RAM steps.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
open UniversalCarbon (innerExpr sqExpr scale plus minus)
open UniversalStereo (Constraint position Realizes)

variable {I α : Type}

def stereoVarsM (atoms : List I) : Meter (List (UniversalStereo.Coord I)) :=
  concatMap atoms fun i => emit (List.finRange 3) fun j => unitOp (i,j)

@[simp] theorem stereoVarsM_out (atoms : List I) :
    (stereoVarsM atoms).out = UniversalStereo.coordinates atoms := rfl

theorem stereoVarsM_steps (atoms : List I) :
    (stereoVarsM atoms).steps = 1 + atoms.length * 11 := by
  simp only [stereoVarsM,concatMap,emit,unitOp,List.length_map,cells_const]
  rfl

def onPartM (u w : Vec α) : Meter (Formula α) :=
  let d := sqExpr u
  let a := innerExpr u w
  (vecEqM (scale a u) (scale d w)).localOp fun eq =>
    .or (.eq (sqExpr w) 0) (.and (.lt 0 d) (.and (.le 0 a) (.and (.le a d) eq)))

def contactM (u v w : Vec α) :=
  (onPartM u w).both ((onPartM u (plus w v)).both
    ((onPartM v (scale (-1) w)).both
      (anyListM (List.finRange 3) fun i => anyListM (List.finRange 3) fun j =>
        cramerM u v w i j) Formula.or) Formula.or) Formula.or

theorem contactM_out (u v w : Vec α) :
    (contactM u v w).out = UniversalStereo.contactTest u v w := rfl

theorem contactM_steps (u v w : Vec α) : (contactM u v w).steps = 115 := by
  simp only [contactM,onPartM,cramerM,vecEqM,Meter.both,Meter.localOp,
    allListM,anyListM,unitOp,cells_const]
  rfl

def constraintM : Constraint I → Meter (Formula (UniversalStereo.Coord I))
  | .disjoint a b c d =>
    (contactM (minus (position b) (position a)) (minus (position d) (position c))
      (minus (position c) (position a))).localOp Formula.not
  | c => unitOp (c.compile position)

theorem constraintM_out (c : Constraint I) :
    (constraintM c).out = c.compile position := by
  cases c <;> rfl

theorem constraintM_bound (c : Constraint I) : (constraintM c).steps ≤ 116 := by
  cases c <;> simp [constraintM,unitOp,Meter.localOp,contactM_steps]

variable [DecidableEq I] (atoms : List I) (cs : List (Constraint I))

def stereoCompileM :=
  (pairListM atoms (fun i j => decide (i ≠ j)) (fun i j =>
    (vecEqM (position i) (position j)).localOp Formula.not)).both
      (allListM cs constraintM) Formula.and

@[simp] theorem stereoCompileM_out :
    (stereoCompileM atoms cs).out = UniversalStereo.compile atoms cs := by
  simp only [stereoCompileM,Meter.both,allListM,constraintM_out]
  rfl

def stereoCompileCost (n k : ℕ) := pairCost n 8 + loop k 116 + 1

theorem stereoCompileM_bound :
    (stereoCompileM atoms cs).steps ≤ stereoCompileCost atoms.length cs.length := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply pairListM_bound le_rfl
    intro i j
    simp only [Meter.localOp,vecEqM,allListM,unitOp,cells_const]
    exact le_rfl
  · exact cells_le le_rfl (fun c _ => constraintM_bound c)

def stereoSolveM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next fun z =>
    decideSatM z.1 z.2

def stereoSolveCost :=
  1 + atoms.length * 11 + stereoCompileCost atoms.length cs.length + 1 +
    work (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) + 1

theorem stereoSolveM_out : (stereoSolveM atoms cs).out = UniversalStereo.solve atoms cs := by
  simp [stereoSolveM,Meter.next,Meter.both,UniversalStereo.solve]

theorem stereoSolveM_steps :
    (stereoSolveM atoms cs).steps =
      1 + atoms.length * 11 + (stereoCompileM atoms cs).steps + 1 +
        work (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) + 1 := by
  simp only [stereoSolveM,Meter.next,Meter.both,stereoVarsM_steps,stereoVarsM_out,
    stereoCompileM_out,decideSatM_steps]

theorem stereoSolveM_spec (full : ∀ i, i ∈ atoms) :
    ((stereoSolveM atoms cs).out = true ↔ ∃ p, Realizes cs p) ∧
      (stereoSolveM atoms cs).steps ≤ stereoSolveCost atoms cs := by
  refine ⟨by rw [stereoSolveM_out,UniversalStereo.solve_iff _ _ full],?_⟩
  rw [stereoSolveM_steps,stereoSolveCost]
  gcongr
  exact stereoCompileM_bound atoms cs

variable (q : UniversalStereo.Coord I → ℚ)

/-- A rational witness needs no list of variable names to eliminate. -/
def stereoCheckM := (stereoCompileM atoms cs).next (checkM q)

def stereoCheckCost :=
  stereoCompileCost atoms.length cs.length + formulaNodes (UniversalStereo.compile atoms cs) + 1

theorem stereoCheckM_out : (stereoCheckM atoms cs q).out = UniversalStereo.check atoms cs q := by
  simp [stereoCheckM,Meter.next,UniversalStereo.check]

theorem stereoCheckM_steps :
    (stereoCheckM atoms cs q).steps =
      (stereoCompileM atoms cs).steps + formulaNodes (UniversalStereo.compile atoms cs) + 1 := by
  simp only [stereoCheckM,Meter.next,stereoCompileM_out,checkM_steps]

theorem stereoCheckM_spec (full : ∀ i, i ∈ atoms) :
    ((stereoCheckM atoms cs q).out = true ↔
      Realizes cs (UniversalStereo.decode (fun x => ↑(q x)))) ∧
      (stereoCheckM atoms cs q).steps ≤ stereoCheckCost atoms cs := by
  refine ⟨by rw [stereoCheckM_out,UniversalStereo.check_iff _ _ _ full],?_⟩
  rw [stereoCheckM_steps,stereoCheckCost]
  gcongr
  exact stereoCompileM_bound atoms cs

theorem stereoSolveCost_eq :
    stereoSolveCost atoms cs =
      11*atoms.length^2 + 15*atoms.length + 117*cs.length + 6 +
        work (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) := by
  unfold stereoSolveCost stereoCompileCost pairCost loop
  ring

theorem stereoCheckCost_eq :
    stereoCheckCost atoms cs =
      11*atoms.length^2 + 4*atoms.length + 117*cs.length + 4 +
        formulaNodes (UniversalStereo.compile atoms cs) := by
  unfold stereoCheckCost stereoCompileCost pairCost loop
  ring

assert_kernel_only stereoSolveCost_eq
assert_kernel_only stereoCheckCost_eq
assert_kernel_only stereoVarsM_steps
assert_kernel_only contactM_out
assert_kernel_only contactM_steps
assert_kernel_only constraintM_out
assert_kernel_only constraintM_bound
assert_kernel_only stereoCompileM_out
assert_kernel_only stereoCompileM_bound
assert_kernel_only stereoSolveM_steps
assert_kernel_only stereoSolveM_spec
assert_kernel_only stereoCheckM_steps
assert_kernel_only stereoCheckM_spec

end TetraStereo.Combinatorics.Universal.Work
