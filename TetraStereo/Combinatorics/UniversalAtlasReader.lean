import TetraStereo.Combinatorics.UniversalAtlasRead
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Charging each repeated row access

A reader is a pair-indexed computation. Preparing the result charges
for the pivot searches. Querying the result separately charges every
nested lookup, including repeated requests for the same denominator.
The depth is bounded by the ambient dimension. These are eager exact
rational RAM costs, including the full suffix of each pivot search.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime

abbrev Reader (I : Type) := I → I → Meter ℚ
variable {I : Type}

def plain (K : Reader I) (i j : I) := (K i j).out

def rankM (K : Reader I) (a i j : I) :=
  ((K a i).both (K a j) (· * ·)).both (K a a) (· / ·)

def reduceM (K : Reader I) (a i j : I) := (K i j).both (rankM K a i j) (· - ·)

def zeroM : Reader I := fun _ _ => unitOp 0

def prepareM (xs : List I) (K : Reader I) : ℕ → Meter (Reader I)
  | 0 => unitOp zeroM
  | k+1 =>
    (first xs fun i => (K i i).localOp (fun x => decide (0 < x))).next fun a =>
    match a with
    | none => unitOp zeroM
    | some v =>
      (prepareM xs (reduceM K v) k).localOp fun F =>
        fun i j => (rankM K v i j).both (F i j) (· + ·)

def seedM [DecidableEq I] (B : Reader I) (o i j : I) :=
  (unitOp (decide (i = j))).next fun eq =>
    if eq then B o i
    else (((B o i).both (B o j) (· + ·)).both (B i j) (· - ·)).localOp (· / 2)

def distancesM (K : Reader I) (i j : I) :=
  ((K i i).both (K j j) (· + ·)).both ((K i j).localOp (2 * ·)) (· - ·)

theorem prepareM_out (xs : List I) (K : Reader I) (k : ℕ) :
    plain (prepareM xs K k).out = recover xs (plain K) k := by
  induction k generalizing K with
  | zero => rfl
  | succ k ih =>
    simp only [prepareM,Meter.next,first,Meter.localOp,recover]
    change plain (match pivot xs (plain K) with
      | none => unitOp zeroM
      | some v => (prepareM xs (reduceM K v) k).localOp fun F =>
        fun i j => (rankM K v i j).both (F i j) (· + ·)).out = _
    cases pivot xs (plain K) with
    | none => rfl
    | some v =>
      funext i j
      exact congrArg (fun u => term (plain K) v i j + u)
        (congrFun (congrFun (ih (reduceM K v)) i) j)

theorem seedM_out [DecidableEq I] (B : Reader I) (o : I) :
    plain (seedM B o) = seed (plain B) o := by
  funext i j
  simp only [plain,seedM,Meter.next,unitOp,Meter.both,Meter.localOp,seed,decide_eq_true_eq]
  split <;> rfl

theorem reader_out [DecidableEq I] (xs : List I) (o : I) (B : Reader I) :
    plain (distancesM (prepareM xs (seedM B o) 3).out) = rebuild xs o (plain B) := by
  change distances (plain (prepareM xs (seedM B o) 3).out) = _
  rw [prepareM_out,seedM_out,rebuild]

assert_kernel_only prepareM_out
assert_kernel_only seedM_out
assert_kernel_only reader_out
end TetraStereo.Combinatorics.UniversalStereo.Atlas
