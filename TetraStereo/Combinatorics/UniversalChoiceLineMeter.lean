import TetraStereo.Combinatorics.UniversalChoiceLine
import TetraStereo.Combinatorics.UniversalChoiceLineMeterSamples

/-!
# Exact arithmetic RAM cost for scalar selection and encoding

The selector computes the feasible sample polynomial once. The encoder
shares it between construction of the singleton formula and the root
rank query. Correctness holds for strict and noncompact inputs. A root
code has a required interpretation only for satisfiable inputs.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open HexagonCage.Runtime hiding select
open Work Cell

def leastM (g : Formula Unit) : Meter (Formula Unit) :=
  let trial := (renameFM (fun _ => true) g).localOp fun h =>
    h.and (.lt (.var true) (.var false))
  let noneEarlier := ((trial.next (eliminateM true)).localOp Formula.not).next
    (renameFM (fun _ => ()))
  noneEarlier.localOp g.and

def leastCost (g : Formula Unit) :=
  formulaNodes g + 1 + stageCost true (earlier g) + 1 + 1 +
    formulaNodes (eliminate true (earlier g)).not + 1 + 1

@[simp] theorem leastM_out (g : Formula Unit) : (leastM g).out = least g := by
  simp only [leastM,Meter.localOp,Meter.next,renameFM_out,eliminateM_out,least,earlier]

theorem leastM_steps (g : Formula Unit) : (leastM g).steps = leastCost g := by
  simp only [leastM,Meter.localOp,Meter.next,renameFM_out,renameFM_steps,
    eliminateM_out,eliminateM_steps,leastCost,earlier]

def selectFromM (f : Formula Unit) (q : List ℚ) := (candidatesM f q).next leastM

def selectFromCost (f : Formula Unit) (q : List ℚ) :=
  q.length + 1 + 1 + leastCost (candidates f q) + 1

@[simp] theorem selectFromM_out (f : Formula Unit) (q : List ℚ) :
    (selectFromM f q).out = selectFrom f q := by
  simp only [selectFromM,Meter.next,candidatesM_out,leastM_out,selectFrom]

theorem selectFromM_steps (f : Formula Unit) (q : List ℚ) :
    (selectFromM f q).steps = selectFromCost f q := by
  simp only [selectFromM,Meter.next,candidatesM_out,candidatesM_steps,leastM_steps,
    selectFromCost]

def selectM (f : Formula Unit) := (sampleCoeffsM f).next (selectFromM f)

def selectCost (f : Formula Unit) :=
  sampleCoeffsCost f + selectFromCost f (sampleCoeffs f) + 1

@[simp] theorem selectM_out (f : Formula Unit) : (selectM f).out = select f := by
  simp only [selectM,Meter.next,sampleCoeffsM_out,selectFromM_out,select]

theorem selectM_steps (f : Formula Unit) : (selectM f).steps = selectCost f := by
  simp only [selectM,Meter.next,sampleCoeffsM_out,sampleCoeffsM_steps,selectFromM_steps,
    selectCost]

def pickCodeM (f : Formula Unit) : Meter RootCode :=
  (sampleCoeffsM f).next fun q => (selectFromM f q).next fun g => encodeRootM g q

def pickCodeCost (f : Formula Unit) :=
  selectCost f + encodeRootCost (select f) (sampleCoeffs f) + 1

@[simp] theorem pickCodeM_out (f : Formula Unit) : (pickCodeM f).out = pickCode f := by
  simp only [pickCodeM,Meter.next,sampleCoeffsM_out,selectFromM_out,encodeRootM_out,pickCode]

theorem pickCodeM_steps (f : Formula Unit) : (pickCodeM f).steps = pickCodeCost f := by
  simp only [pickCodeM,Meter.next,sampleCoeffsM_out,sampleCoeffsM_steps,selectFromM_out,
    selectFromM_steps,encodeRootM_steps,pickCodeCost,selectCost,select]
  omega

theorem pickCodeM_spec (f : Formula Unit) (h : f.Sat) :
    (∃! x : ℝ, Represents (pickCodeM f).out x ∧ f.Holds (fun _ => x)) ∧
    (readCoeffs (pickCodeM f).out.1).natDegree ≤ Energy.cutBound () f + 1 ∧
    (pickCodeM f).steps = pickCodeCost f := by
  rw [pickCodeM_out]
  obtain ⟨x,hx,_⟩ := select_exists f h
  have hx' := pickCode_spec f x hx
  exact ⟨⟨x,⟨hx',select_holds f x hx⟩,fun _ hy => hy.1.unique hx'⟩,
    pickCode_degree f,pickCodeM_steps f⟩

assert_kernel_only leastM_out
assert_kernel_only leastM_steps
assert_kernel_only selectM_out
assert_kernel_only selectM_steps
assert_kernel_only pickCodeM_out
assert_kernel_only pickCodeM_steps
assert_kernel_only pickCodeM_spec

end TetraStereo.Combinatorics.Universal.Choice
