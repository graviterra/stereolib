import TetraStereo.Combinatorics.UniversalPackingDecide
import TetraStereo.Combinatorics.UniversalMeterStereo

/-!
# Cost of a local projection

Same eager arithmetic RAM as the mixed stereo solver. Each footprint
comes from at most four labels. A row and a footprint use fixed-size
templates. Charge all list loops and the actual projected formula stages.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}
open HexagonCage.Runtime Work
variable [DecidableEq J] [DecidableEq B] (r : B → Arms J)

omit [DecidableEq J] [DecidableEq B] in
theorem coord_length {A : Type} (xs : List A) :
    (coordinates xs).length = xs.length * 3 :=
  (List.length_product xs (List.finRange 3)).trans (by rw [List.length_finRange])

def Query.testM : Query J B → Meter (Formula (Name J B))
  | .apart a b => (vecEqM (point a) (point b)).localOp Formula.not
  | .ask (.disjoint a b c d) =>
    (contactM (minus (point b) (point a)) (minus (point d) (point c))
      (minus (point c) (point a))).localOp Formula.not
  | q => unitOp q.test

omit [DecidableEq J] [DecidableEq B] in
@[simp] theorem Query.testM_out (q : Query J B) : q.testM.out = q.test := by
  cases q with
  | ask c => cases c <;> rfl
  | _ => rfl

def Query.base : Query J B → ℕ
  | .apart _ _ => 8
  | .ask (.disjoint ..) => 116
  | _ => 1

omit [DecidableEq J] [DecidableEq B] in
theorem Query.testM_steps (q : Query J B) : q.testM.steps = q.base := by
  cases q with
  | ask c => cases c <;> simp [testM,base,unitOp,Meter.localOp,contactM_steps]
  | apart a b => rfl
  | live _ => rfl

def shadowsM (xs : List B) : Meter (List (Name J B)) :=
  (stereoVarsM xs).next fun ys => emit ys (fun z => unitOp (.inr z))

omit [DecidableEq J] [DecidableEq B] in
@[simp] theorem shadowsM_out (xs : List B) :
    (shadowsM (J:=J) xs).out = shadows xs := rfl

omit [DecidableEq J] [DecidableEq B] in
theorem shadowsM_steps (xs : List B) :
    (shadowsM (J:=J) xs).steps = 1 + xs.length * 11 + loop (xs.length * 3) 1 + 1 := by
  simp only [shadowsM,Meter.next,stereoVarsM_steps,stereoVarsM_out,emit,unitOp,
    cells_const,coord_length]

def localM (q : Query J B) :=
  (unitOp q.refs).next fun xs =>
    ((shadowsM xs).both ((allListM xs fun x => unitOp (row r x)).both q.testM Formula.and)
      Prod.mk).next fun z => projectM z.1 z.2

def localCost (q : Query J B) :=
  let n := q.refs.length
  1 + ((1 + n * 11 + loop (n*3) 1 + 1 + (loop n 1 + q.base + 1) + 1) +
    stages (shadows q.refs) (innerTest r q) + 1) + 1

@[simp] theorem localM_out (q : Query J B) : (localM r q).out = localTest r q := by
  simp only [localM,Meter.next,Meter.both,allListM,unitOp,Query.testM_out,shadowsM_out,
    projectM_out,innerTest,localTest]

theorem localM_steps (q : Query J B) : (localM r q).steps = localCost r q := by
  simp only [localM,Meter.next,Meter.both,allListM,unitOp,Query.testM_out,shadowsM_out,
    projectM_steps,Query.testM_steps,shadowsM_steps,cells_const,innerTest,localCost]

assert_kernel_only Query.testM_steps
assert_kernel_only localM_out
assert_kernel_only localM_steps
end TetraStereo.Combinatorics.Universal.Packing
