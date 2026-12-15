import TetraStereo.Combinatorics.UniversalNoiseMeter

/-!
# Executing rational reports against compiled sensor tests

Each flag answers a separate existence question over real latent coordinates.
Both flags can be false, or both can be true. A report supplies rational
readings and a rational scale. The physical decoding guarantee uses scales
at least zero. The arithmetic RAM meter charges eager syntax traversal,
including one unit per rational operation or input access, independently
of bit length. The batch builds the tests and threshold once.
-/

namespace TetraStereo.Combinatorics.Universal.Noise
open HexagonCage.Runtime Work
variable {α ι : Type}

abbrev Tests (ι : Type) := Formula (Report ι) × Formula (Report ι)
abbrev Sample (ι : Type) := (ι → ℚ) × ℚ

def reportQ (z : ι → ℚ) (r : ℚ) : Report ι → ℚ := Sum.elim z (fun _ => r)

theorem cast_reportQ (z : ι → ℚ) (r : ℚ) :
    (fun i => (reportQ z r i : ℝ)) = report (fun i => z i) r := by
  funext i
  cases i <;> rfl

def evaluateM (g : Tests ι) (z : ι → ℚ) (r : ℚ) : Meter (Bool × Bool) :=
  (unitOp (reportQ z r)).next fun w =>
    (Work.checkM w g.1).both (Work.checkM w g.2) Prod.mk

def evaluateCost (g : Tests ι) := 1 + (formulaNodes g.1 + formulaNodes g.2 + 1) + 1

theorem evaluateM_steps (g : Tests ι) (z : ι → ℚ) (r : ℚ) :
    (evaluateM g z r).steps = evaluateCost g := by
  simp only [evaluateM,Meter.next,Meter.both,unitOp,Work.checkM_steps,evaluateCost]

theorem evaluateM_iff (g : Tests ι) (z : ι → ℚ) (r : ℚ) :
    ((evaluateM g z r).out.1 = true ↔ g.1.Holds (report (fun i => z i) r)) ∧
    ((evaluateM g z r).out.2 = true ↔ g.2.Holds (report (fun i => z i) r)) := by
  simp only [evaluateM,Meter.next,Meter.both,unitOp,Work.checkM_out,Formula.check_iff,
    cast_reportQ,iff_self,and_self]

/-- One eager pass through the batch retains the outputs and the work count. -/
def evaluateManyM (g : Tests ι) : List (Sample ι) → Meter (List (Bool × Bool))
  | [] => unitOp []
  | s :: ss => (evaluateM g s.1 s.2).both (evaluateManyM g ss) List.cons

theorem evaluateManyM_steps (g : Tests ι) (ss : List (Sample ι)) :
    (evaluateManyM g ss).steps = loop ss.length (evaluateCost g) := by
  induction ss with
  | nil => simp [evaluateManyM,loop,unitOp]
  | cons s ss ih =>
    rw [evaluateManyM,Meter.both]
    simp only [evaluateM_steps,ih,loop,List.length_cons,Nat.succ_mul]
    omega

variable (P : Sensor α ι) (t : ℕ) (A B : Formula α)

def Correct [Fintype ι] (z : ι → ℚ) (r : ℚ) (v : Bool × Bool) : Prop :=
  (v.1 = true ↔ Explains P t A r (fun i => z i)) ∧
  (v.2 = true ↔ Explains P t B r (fun i => z i))

variable [DecidableEq α] [DecidableEq ι] (xs : List α) (is : List ι)

/-- Build just the two report tests when no threshold is needed. -/
def queryM (z : ι → ℚ) (r : ℚ) :=
  ((acceptM P t A xs is).both (acceptM P t B xs is) Prod.mk).next fun g =>
    evaluateM g z r

def queryCost :=
  acceptCost P t A xs is + acceptCost P t B xs is + 1 +
    evaluateCost (accept P xs is t A,accept P xs is t B) + 1

theorem queryM_steps (z : ι → ℚ) (r : ℚ) :
    (queryM P t A B xs is z r).steps = queryCost P t A B xs is := by
  simp only [queryM,Meter.next,Meter.both,acceptM_out,acceptM_steps,evaluateM_steps,queryCost]

def batchM (ss : List (Sample ι)) :=
  (compileM P t A B xs is).next fun p =>
    (evaluateManyM p.1 ss).localOp (fun v => (v,p.2))

def batchCost (n : ℕ) :=
  compileCost P t A B xs is +
    (loop n (evaluateCost (accept P xs is t A,accept P xs is t B)) + 1) + 1

theorem batchM_steps (ss : List (Sample ι)) :
    (batchM P t A B xs is ss).steps = batchCost P t A B xs is ss.length := by
  simp only [batchM,Meter.next,Meter.localOp,compileM_steps,compileM_out,evaluateManyM_steps,
    batchCost]

variable [Fintype ι] (full : ∀ i, i ∈ xs) (all : ∀ i, i ∈ is) (nd : is.Nodup)
include full all nd

theorem evaluateM_spec (z : ι → ℚ) (r : ℚ) :
    Correct P t A B z r (evaluateM (compileM P t A B xs is).out.1 z r).out := by
  have h := compileM_spec P t A B xs is full all nd
  have e := evaluateM_iff (compileM P t A B xs is).out.1 z r
  exact ⟨e.1.trans (h.1 _ _),e.2.trans (h.2.1 _ _)⟩

theorem queryM_spec (z : ι → ℚ) (r : ℚ) :
    let m := queryM P t A B xs is z r
    Correct P t A B z r m.out ∧ m.steps = queryCost P t A B xs is := by
  refine ⟨?_,queryM_steps P t A B xs is z r⟩
  have h := evaluateM_spec P t A B xs is full all nd z r
  rw [compileM_out] at h
  simp only [queryM,Meter.next,Meter.both,acceptM_out]
  exact h

theorem batchM_spec (ss : List (Sample ι)) :
    let m := batchM P t A B xs is ss
    List.Forall₂ (fun s v => Correct P t A B s.1 s.2 v) ss m.out.1 ∧
    Choice.Rate.Answer {r | 0 ≤ r ∧ ¬ Decodes P t A B r} m.out.2.1 m.out.2.2 ∧
    m.steps = batchCost P t A B xs is ss.length := by
  refine ⟨?_,(compileM_spec P t A B xs is full all nd).2.2.1,batchM_steps P t A B xs is ss⟩
  induction ss with
  | nil => exact .nil
  | cons s ss ih => exact .cons (evaluateM_spec P t A B xs is full all nd s.1 s.2) ih

assert_kernel_only cast_reportQ
assert_kernel_only evaluateM_steps
assert_kernel_only evaluateM_iff
assert_kernel_only evaluateManyM_steps
assert_kernel_only queryM_steps
assert_kernel_only batchM_steps
assert_kernel_only evaluateM_spec
assert_kernel_only queryM_spec
assert_kernel_only batchM_spec

private def exampleTests : Tests Unit :=
  (.le (.var (.inl ())) (.var (.inr ())), .lt 0 (.var (.inl ())))

#guard (evaluateManyM exampleTests
  [(fun _ => 0,1),(fun _ => 1/2,1/2),(fun _ => 1,1/2)]).out ==
  [(true,false),(true,true),(false,true)]
#guard (evaluateM exampleTests (fun _ => 1) 1).steps == 9

private def exampleSensor : Sensor Empty Unit := ⟨fun _ => 2,fun _ => 1⟩

#guard (queryM exampleSensor 0 .top .bot [] [()] (fun _ => 3) 1).out == (true,false)
#guard (queryM exampleSensor 0 .top .top [] [()] (fun _ => 8) 0).out == (false,false)
#guard (queryM exampleSensor 1 .top .top [] [()] (fun _ => 8) 0).out == (true,true)

end TetraStereo.Combinatorics.Universal.Noise
