import TetraStereo.Combinatorics.UniversalPackingMeter

/-!
# Eager cost of shared-parameter decision on arbitrary incidence graphs

Include bridge validity, distinctness on all sites, every local constraint,
both name lists, both kinds of projection and the ground rational check.
Costs refer to the arithmetic RAM, with random access to each arm record.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}
open HexagonCage.Runtime Work
variable [DecidableEq J] [DecidableEq B] (r : B → Arms J)

variable (js : List J) (bs : List B) (cs : List (Constraint (Site J B)))

def sitesM : Meter (List (Site J B)) :=
  append (emit js fun i => unitOp (.inl i)) (emit bs fun x => unitOp (.inr x))

def namesM : Meter (List (Name J B)) :=
  append ((stereoVarsM js).next fun zs => emit zs (fun z => unitOp (.inl (.inl z))))
    (emit bs fun x => unitOp (.inl (.inr x)))

def sitesCost (j b : ℕ) := loop j 1 + loop b 1 + j + 1
def namesCost (j b : ℕ) := 1 + j*11 + loop (j*3) 1 + 1 + loop b 1 + j*3 + 1

omit [DecidableEq J] [DecidableEq B] in
@[simp] theorem sitesM_out : (sitesM js bs).out = sites js bs := rfl

omit [DecidableEq J] [DecidableEq B] in
@[simp] theorem namesM_out : (namesM js bs).out = names js bs := rfl

omit [DecidableEq J] [DecidableEq B] in
theorem sitesM_steps : (sitesM js bs).steps = sitesCost js.length bs.length := by
  simp only [sitesM,sitesCost,append,emit,unitOp,cells_const,List.length_map]

omit [DecidableEq J] [DecidableEq B] in
theorem namesM_steps : (namesM js bs).steps = namesCost js.length bs.length := by
  simp only [namesM,namesCost,append,Meter.next,stereoVarsM_steps,stereoVarsM_out,emit,
    unitOp,cells_const,List.length_map,coord_length]

def testsM (xs : List (Site J B)) :=
  (allListM bs (fun x => localM r (.live x))).both
    ((pairListM xs (fun i j => decide (i ≠ j)) (fun i j => localM r (.apart i j))).both
      (allListM cs fun c => localM r (.ask c)) Formula.and) Formula.and

def testsCost (xs : List (Site J B)) :=
  cells bs (fun x => localCost r (.live x)) +
    (cells xs (fun i => loop xs.length 1 +
      cells (xs.filter fun j => decide (i ≠ j)) (fun j => localCost r (.apart i j)) + 1) +
      cells cs (fun c => localCost r (.ask c)) + 1) + 1

@[simp] theorem testsM_out (xs : List (Site J B)) :
    (testsM r bs cs xs).out = joint r bs xs cs := by
  simp only [testsM,Meter.both,pairListM,allListM,Meter.next,select,unitOp,localM_out,
    joint,available,observed]

theorem testsM_steps (xs : List (Site J B)) :
    (testsM r bs cs xs).steps = testsCost r bs cs xs := by
  simp only [testsM,Meter.both,pairListM,allListM,Meter.next,select,unitOp,localM_steps,
    cells_const,testsCost]

def solveM :=
  ((namesM js bs).both ((sitesM js bs).next (testsM r bs cs)) Prod.mk).next
    fun z => decideSatM z.1 z.2

def cost :=
  namesCost js.length bs.length +
    (sitesCost js.length bs.length + testsCost r bs cs (sites js bs) + 1) + 1 +
    work (names js bs) (instanceTest r js bs cs) + 1

theorem solveM_out : (solveM r js bs cs).out = solve r js bs cs := by
  simp only [solveM,Meter.next,Meter.both,sitesM_out,namesM_out,testsM_out,
    decideSatM_out,solve,instanceTest]

theorem solveM_steps : (solveM r js bs cs).steps = cost r js bs cs := by
  simp only [solveM,Meter.next,Meter.both,sitesM_steps,namesM_steps,testsM_steps,
    sitesM_out,namesM_out,testsM_out,decideSatM_steps,cost,instanceTest]

theorem solveM_spec (j : ∀ i, i ∈ js) (b : ∀ x, x ∈ bs) :
    ((solveM r js bs cs).out = true ↔ ∃ p, Drawing r cs p) ∧
    (solveM r js bs cs).steps = cost r js bs cs :=
  ⟨by rw [solveM_out,solve_iff r js bs cs j b],solveM_steps r js bs cs⟩

assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only solveM_spec
end TetraStereo.Combinatorics.Universal.Packing
