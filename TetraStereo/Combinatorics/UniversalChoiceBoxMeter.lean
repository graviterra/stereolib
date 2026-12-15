import TetraStereo.Combinatorics.UniversalChoiceBoxSeed
import TetraStereo.Combinatorics.UniversalCellAlgebraicMeterRank

/-!
# Cost of checking and enclosing a ranked root

Charge construction of the exact rank-query tree once per call.
Rational midpoint probes pay for every formula node of the guards on
the selected path. The uniform bound uses the maximum weighted path
and is affine in the number of requested fractional bits for fixed
input. The model gives rational RAM work, with unbounded word sizes.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
open HexagonCage.Runtime Work

def atQM (v : ℚ) : Branch Unit ℤ → Meter ℤ
  | .leaf k => unitOp k
  | .fork g l r => (checkM (fun _ => v) g).next fun yes =>
    if yes then atQM v l else atQM v r

def atQCost : Branch Unit ℤ → ℕ
  | .leaf _ => 1
  | .fork g l r => formulaNodes g + max (atQCost l) (atQCost r) + 1

@[simp] theorem atQM_out (v : ℚ) (t : Branch Unit ℤ) :
    (atQM v t).out = atQ v t := by
  induction t with
  | leaf => rfl
  | fork g l r hl hr =>
    simp only [atQM,Meter.next,checkM_out,atQ]
    split <;> assumption

theorem atQM_steps (v : ℚ) (t : Branch Unit ℤ) :
    (atQM v t).steps ≤ atQCost t := by
  induction t with
  | leaf => exact le_rfl
  | fork g l r hl hr =>
    simp only [atQM,Meter.next,checkM_steps,atQCost]
    split <;> omega

def beforeM (t : Branch Unit ℤ) (j : ℕ) (v : ℚ) :=
  (atQM v t).localOp fun z => decide (4*(j:ℤ) < z)

def halfM (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) :=
  (unitOp (midQ b)).next fun m =>
    (beforeM t j m).localOp fun yes => if yes then (b.1,m) else (m,b.2)

@[simp] theorem halfM_out (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) :
    (halfM t j b).out = half t j b := by
  simp only [halfM,half,beforeM,before,Meter.next,Meter.localOp,unitOp,atQM_out]

theorem halfM_steps (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) :
    (halfM t j b).steps ≤ atQCost t + 4 := by
  simp only [halfM,beforeM,Meter.next,Meter.localOp,unitOp]
  have := atQM_steps (midQ b) t
  omega

def shrinkM (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) : ℕ → Meter Bracket
  | 0 => unitOp b
  | n+1 => (shrinkM t j b n).next (halfM t j)

@[simp] theorem shrinkM_out (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) (n : ℕ) :
    (shrinkM t j b n).out = shrink t j b n := by
  induction n <;> simp_all only [shrinkM,shrink,Meter.next,unitOp,halfM_out]

theorem shrinkM_steps (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) (n : ℕ) :
    (shrinkM t j b n).steps ≤ 1 + n * (atQCost t + 5) := by
  induction n with
  | zero => simp [shrinkM,unitOp]
  | succ n ih =>
    simp only [shrinkM,Meter.next,Nat.succ_mul]
    have := halfM_steps t j (shrinkM t j b n).out
    omega

def checkCodeM (c : RootCode) :=
  (rankQueryM c.1).next fun t => (seedM c.1).next fun s => beforeM t c.2 s.2.2

def checkCodeCost (c : RootCode) :=
  rankQueryCost c.1 + (seedCost c.1 + (atQCost (rankQuery c.1) + 1) + 1) + 1

@[simp] theorem checkCodeM_out (c : RootCode) :
    (checkCodeM c).out = checkCode c := by
  simp only [checkCodeM,Meter.next,rankQueryM_out,seedM_out,beforeM,Meter.localOp,
    atQM_out,checkCode,before]

theorem checkCodeM_steps (c : RootCode) :
    (checkCodeM c).steps ≤ checkCodeCost c := by
  simp only [checkCodeM,Meter.next,rankQueryM_out,rankQueryM_steps,seedM_out,seedM_steps,
    beforeM,Meter.localOp,checkCodeCost]
  have := atQM_steps (bracket c.1).2 (rankQuery c.1)
  omega

def encloseM (c : RootCode) (k : ℕ) :=
  (rankQueryM c.1).next fun t =>
    (seedM c.1).next fun s => shrinkM t c.2 s.2 (s.1 + 1 + k)

def encloseCost (c : RootCode) (k : ℕ) :=
  rankQueryCost c.1 +
    (seedCost c.1 + (1 + depth c.1 k * (atQCost (rankQuery c.1) + 5)) + 1) + 1

@[simp] theorem encloseM_out (c : RootCode) (k : ℕ) :
    (encloseM c k).out = enclose c k := by
  simp only [encloseM,Meter.next,rankQueryM_out,seedM_out,shrinkM_out,enclose,depth]

theorem encloseM_steps (c : RootCode) (k : ℕ) :
    (encloseM c k).steps ≤ encloseCost c k := by
  simp only [encloseM,Meter.next,rankQueryM_out,rankQueryM_steps,seedM_out,seedM_steps,
    encloseCost,depth]
  have := shrinkM_steps (rankQuery c.1) c.2 (bracket c.1) (exponent c.1 + 1 + k)
  omega

theorem encloseCost_add (c : RootCode) (k d : ℕ) :
    encloseCost c (k+d) = encloseCost c k + d * (atQCost (rankQuery c.1) + 5) := by
  unfold encloseCost depth
  ring

assert_kernel_only checkCodeM_out
assert_kernel_only checkCodeM_steps
assert_kernel_only encloseM_out
assert_kernel_only encloseM_steps
assert_kernel_only encloseCost_add

end TetraStereo.Combinatorics.Universal.Choice
