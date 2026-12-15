import TetraStereo.Combinatorics.UniversalFlipMotion

/-!
# Eager arithmetic work for all seven cuts

Each comparison, select or rational arithmetic operation is a local
step. Labels and input fields are fixed addresses. Six choices cost
six bit comparisons, six selections and six control or packing steps.
The three leading minors share ab·ac and the first off-diagonal square.
Per cut this uses 4 additions, 7 subtractions, 11 multiplications and
3 halvings, plus 3 rational comparisons, 2 Boolean combinations and
5 continuation steps. The seven masks form a fixed constant table.

The bound counts arithmetic RAM steps, without a bound on the bit size
of rational numerators and denominators. A negative result on its own
does not certify a realizable input box.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonCage.Runtime

private def selectM (i j : Bool) (a b : ℚ) :=
  (unitOp (decide (i = j))).localOp fun same => if same then b else a

def pickM (lo hi : Six) (c : Bits) :=
  (selectM (c 0) (c 1) lo.ab hi.ab).next fun ab =>
  (selectM (c 0) (c 2) lo.ac hi.ac).next fun ac =>
  (selectM (c 0) (c 3) lo.ad hi.ad).next fun ad =>
  (selectM (c 1) (c 2) lo.bc hi.bc).next fun bc =>
  (selectM (c 1) (c 3) lo.bd hi.bd).next fun bd =>
  (selectM (c 2) (c 3) lo.cd hi.cd).localOp fun cd => Six.mk ab ac ad bc bd cd

@[simp] theorem pickM_out (lo hi : Six) (c : Bits) : (pickM lo hi c).out = pick lo hi c := by
  simp only [pickM,selectM,Meter.next,Meter.localOp,unitOp,decide_eq_true_eq,pick]

theorem pickM_steps (lo hi : Six) (c : Bits) : (pickM lo hi c).steps = 18 := rfl

private def halfM (x y z : ℚ) :=
  ((unitOp (x + y)).localOp (· - z)).localOp (· / 2)

def testM (s : Six) :=
  (halfM s.ab s.ac s.bc).next fun a =>
  (halfM s.ab s.ad s.bd).next fun b =>
  (halfM s.ac s.ad s.cd).next fun c =>
  (unitOp (s.ab*s.ac)).next fun u =>
  (unitOp (a*a)).next fun aa =>
    let one := unitOp (decide (0 < s.ab))
    let two := (unitOp (u-aa)).localOp fun d => decide (0 < d)
    let abc := ((unitOp (2*a)).localOp (· * b)).localOp (· * c)
    let pos := (unitOp (u*s.ad)).both abc (· + ·)
    let subC := pos.both ((unitOp (c*c)).localOp (s.ab * ·)) (· - ·)
    let subB := subC.both ((unitOp (b*b)).localOp (s.ac * ·)) (· - ·)
    let det := subB.both (unitOp (s.ad*aa)) (· - ·)
    (one.and two).and (det.localOp fun d => decide (0 < d))

@[simp] theorem testM_out (s : Six) : (testM s).out = test s := by
  simp only [testM,halfM,Meter.next,Meter.localOp,Meter.both,Meter.and,unitOp,test,pow_two]

theorem testM_steps (s : Six) : (testM s).steps = 35 := rfl

private def allCutsM (lo hi : Six) : List Bits → Meter Bool
  | [] => unitOp true
  | c::cs => ((pickM lo hi c).next testM).and (allCutsM lo hi cs)

private theorem allCutsM_out (lo hi : Six) (cs : List Bits) :
    (allCutsM lo hi cs).out = cs.all fun c => test (pick lo hi c) := by
  induction cs <;> simp_all only [allCutsM,Meter.and,Meter.both,Meter.next,unitOp,
    testM_out,pickM_out,List.all_cons,List.all_nil]

private theorem allCutsM_steps (lo hi : Six) (cs : List Bits) :
    (allCutsM lo hi cs).steps = loop cs.length 54 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [allCutsM,Meter.and,Meter.both,Meter.next,pickM_steps,testM_steps,ih,
      loop,List.length_cons,Nat.succ_mul]
    omega

def lockedM (lo hi : Six) := allCutsM lo hi seven

@[simp] theorem lockedM_out (lo hi : Six) : (lockedM lo hi).out = locked lo hi :=
  allCutsM_out lo hi seven

theorem lockedM_steps (lo hi : Six) : (lockedM lo hi).steps = 386 :=
  allCutsM_steps lo hi seven

theorem lockedM_motion {lo hi : Six} {p q : Pose}
    (hp : p ∈ region lo.table hi.table) (hq : q ∈ region lo.table hi.table) :
    JoinedIn (region lo.table hi.table) p q ↔
      0 ≤ orient p * orient q ∨ (lockedM lo hi).out = false := by
  rw [lockedM_out,seven_motion hp hq]

assert_kernel_only pickM_out
assert_kernel_only pickM_steps
assert_kernel_only testM_out
assert_kernel_only testM_steps
assert_kernel_only lockedM_out
assert_kernel_only lockedM_steps
assert_kernel_only lockedM_motion

end TetraStereo.Combinatorics.Universal.Flip
