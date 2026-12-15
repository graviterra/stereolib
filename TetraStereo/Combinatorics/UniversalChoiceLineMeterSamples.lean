import TetraStereo.Combinatorics.UniversalChoiceLineSamples
import TetraStereo.Combinatorics.UniversalCellDecode

/-!
# Work of finding a feasible sample polynomial

Each attempted branch pays for building the equality and deciding
feasibility. A later branch is entered only after failure. The two
unit shifts use rational Horner steps on coefficient lists, including
all trailing zeros. All charges are arithmetic RAM steps.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open HexagonCage.Runtime Work Cell

def linearStepM (c a : ℚ) : List ℚ → Meter (List ℚ)
  | [] => unitOp [a]
  | b::bs => (linearStepM c b bs).localOp ((a + c*b)::·)

@[simp] theorem linearStepM_out (c a : ℚ) (q : List ℚ) :
    (linearStepM c a q).out = linearStep c a q := by
  induction q generalizing a <;> simp_all only [linearStepM,linearStep,unitOp,Meter.localOp]

theorem linearStepM_steps (c a : ℚ) (q : List ℚ) :
    (linearStepM c a q).steps = q.length + 1 := by
  induction q generalizing a <;>
    simp_all only [linearStepM,unitOp,Meter.localOp,List.length_nil,List.length_cons]

theorem linearStep_length (c a : ℚ) (q : List ℚ) :
    (linearStep c a q).length = q.length + 1 := by
  induction q generalizing a <;>
    simp_all only [linearStep,List.length_nil,List.length_cons]

def translateM (c : ℚ) : List ℚ → Meter (List ℚ)
  | [] => unitOp []
  | a::as => (translateM c as).next (linearStepM c a)

def translateCost : ℕ → ℕ
  | 0 => 1
  | n+1 => translateCost n + (n+1) + 1

theorem translate_length (c : ℚ) (q : List ℚ) :
    (translate c q).length = q.length := by
  induction q <;> simp_all only [translate,linearStep_length,List.length_cons]

@[simp] theorem translateM_out (c : ℚ) (q : List ℚ) :
    (translateM c q).out = translate c q := by
  induction q <;> simp_all only [translateM,translate,unitOp,Meter.next,linearStepM_out]

theorem translateM_steps (c : ℚ) (q : List ℚ) :
    (translateM c q).steps = translateCost q.length := by
  induction q <;> simp_all only [translateM,unitOp,Meter.next,linearStepM_steps,translateM_out,
    translate_length,translateCost,List.length_nil,List.length_cons]

def coeffsM (p : UP Unit) := emit p (evalQM (fun _ => 0))

@[simp] theorem coeffsM_out (p : UP Unit) : (coeffsM p).out = coeffs p := by
  simp only [coeffsM,emit,evalQM_out,coeffs]

theorem coeffsM_steps (p : UP Unit) : (coeffsM p).steps = cells p exprNodes := by
  simp only [coeffsM,emit,evalQM_steps]

def candidatesM (f : Formula Unit) (q : List ℚ) : Meter (Formula Unit) :=
  (codeExprM q).localOp fun e => f.and (.eq e 0)

@[simp] theorem candidatesM_out (f : Formula Unit) (q : List ℚ) :
    (candidatesM f q).out = candidates f q := by
  simp only [candidatesM,Meter.localOp,codeExprM_out,candidates]

theorem candidatesM_steps (f : Formula Unit) (q : List ℚ) :
    (candidatesM f q).steps = q.length + 1 + 1 := by
  simp only [candidatesM,Meter.localOp,codeExprM_steps]

def attemptM (f : Formula Unit) (q : List ℚ) (k : Unit → Meter (List ℚ)) :=
  ((candidatesM f q).next (decideSatM [()])).next fun b => if b then unitOp q else k ()

def attemptCost (f : Formula Unit) (q : List ℚ) (k : ℕ) :=
  q.length + 1 + 1 + work [()] (candidates f q) + 1 + (if acceptsRoot f q then 1 else k) + 1

theorem attemptM_out (f : Formula Unit) (q : List ℚ) (k : Unit → Meter (List ℚ)) :
    (attemptM f q k).out = if acceptsRoot f q then q else (k ()).out := by
  simp only [attemptM,Meter.next,candidatesM_out,decideSatM_out,acceptsRoot]
  split <;> rfl

theorem attemptM_steps (f : Formula Unit) (q : List ℚ) (k : Unit → Meter (List ℚ)) :
    (attemptM f q k).steps = attemptCost f q (k ()).steps := by
  simp only [attemptM,Meter.next,candidatesM_steps,candidatesM_out,decideSatM_out,
    decideSatM_steps,attemptCost,acceptsRoot]
  split <;> rfl

def trialM (f : Formula Unit) (p : UP Unit) : Meter (List ℚ) :=
  (coeffsM p).next fun q =>
    attemptM f q fun _ =>
      ((derivM p).next coeffsM).next fun d =>
        attemptM f d fun _ =>
          (translateM 1 q).next fun l =>
            attemptM f l fun _ => translateM (-1) q

def trialCost (f : Formula Unit) (p : UP Unit) :=
  let q := coeffs p
  let d := UP.deriv p
  let shift := translateCost q.length
  let ends := shift + attemptCost f (translate 1 q) shift + 1
  let critical := p.tail.length + 1 + 1 + cells d exprNodes + 1 +
    attemptCost f (coeffs d) ends + 1
  cells p exprNodes + attemptCost f q critical + 1

@[simp] theorem trialM_out (f : Formula Unit) (p : UP Unit) :
    (trialM f p).out = trial f p := by
  simp only [trialM,Meter.next,attemptM_out,coeffsM_out,derivM_out,translateM_out,trial]

theorem trialM_steps (f : Formula Unit) (p : UP Unit) :
    (trialM f p).steps = trialCost f p := by
  have hd : (derivM p).steps = p.tail.length + 1 + 1 := by
    simp only [derivM,Meter.localOp,derivFromM_steps]
  simp only [trialM,Meter.next,attemptM_steps,coeffsM_out,coeffsM_steps,derivM_out,hd,
    translateM_steps,translateM_out,trialCost]

def sampleCoeffsM (f : Formula Unit) :=
  ((cutProductM f).localOp (0::·)).next (trialM f)

def sampleCoeffsCost (f : Formula Unit) :=
  cutProductCost f + 1 + trialCost f (anchored f) + 1

@[simp] theorem sampleCoeffsM_out (f : Formula Unit) :
    (sampleCoeffsM f).out = sampleCoeffs f := by
  simp only [sampleCoeffsM,Meter.next,Meter.localOp,cutProductM_out,trialM_out,
    sampleCoeffs,anchored]

theorem sampleCoeffsM_steps (f : Formula Unit) :
    (sampleCoeffsM f).steps = sampleCoeffsCost f := by
  simp only [sampleCoeffsM,Meter.next,Meter.localOp,cutProductM_out,cutProductM_steps,
    trialM_steps,sampleCoeffsCost,anchored]

assert_kernel_only translateM_out
assert_kernel_only translateM_steps
assert_kernel_only trialM_out
assert_kernel_only trialM_steps
assert_kernel_only sampleCoeffsM_out
assert_kernel_only sampleCoeffsM_steps

end TetraStereo.Combinatorics.Universal.Choice
