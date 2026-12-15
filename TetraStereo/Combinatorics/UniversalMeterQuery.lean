import TetraStereo.Combinatorics.UniversalMeterPoly
import TetraStereo.Combinatorics.UniversalMeterBranch
import TetraStereo.Combinatorics.UniversalQuery

/-!
# Meter every branch and pseudo-remainder of a signed root query

The integer exponent used for the left end is evaluated by parity.
The recursive index decreases its fuel on both the zero and nonzero
coefficient branches. Only parameter-dependent tests demand both.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type}

def endAuxM : ℕ → UP α → Bool → Meter (Branch α ℤ)
  | 0, _, _ => unitOp (.leaf 0)
  | k+1, p, b =>
    (leadM p).next fun a => guardM a
      (fun _ => (dropM p).next fun q => endAuxM k q b)
      (fun _ => (staticM a).next fun t => (lengthM p).next fun l =>
        bindM t fun s => unitOp (.leaf (s * if b then 1 else if (l-1)%2 = 0 then 1 else -1)))

theorem phase (n : ℕ) : (-1:ℤ)^n = if n%2 = 0 then 1 else -1 := by
  split
  next h =>
    have e : n = 2*(n/2) := by omega
    conv => lhs; rw [e,pow_mul]
    norm_num
  next h =>
    have e : n = 2*(n/2)+1 := by omega
    conv => lhs; rw [e,pow_succ,pow_mul]
    norm_num

theorem endAuxM_out (k : ℕ) (p : UP α) (b : Bool) :
    (endAuxM k p b).out = UP.endAux k p b := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp [endAuxM,UP.endAux,Meter.next,leadM_out,dropM_out,lengthM_out,ih,unitOp,phase]

def endM (p : UP α) (b : Bool) := (lengthM p).next fun l => endAuxM l p b

@[simp] theorem endM_out (p : UP α) (b : Bool) : (endM p b).out = UP.endSign p b := by
  simp [endM,UP.endSign,Meter.next,lengthM_out,endAuxM_out]

def supportM : Conditions α → Meter (Branch α (UP α))
  | [] => unitOp (.leaf [1])
  | (p,_)::ps =>
    (supportM ps).next fun t => bindM t fun f =>
      (endM p true).next fun u => bindM u fun s =>
        if s = 0 then unitOp (.leaf f) else (timesM p f).localOp Branch.leaf

@[simp] theorem supportM_out (ps : Conditions α) : (supportM ps).out = supportProduct ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,i⟩ := a
    simp [supportM,supportProduct,Meter.next,ih,apply_ite Meter.out,unitOp,Meter.localOp,timesM_out]

def indexAuxM : ℕ → UP α → UP α → Meter (Branch α ℤ)
  | 0, _, _ => unitOp (.leaf 0)
  | k+1, n, d =>
    (leadM d).next fun a => guardM a
      (fun _ => (dropM d).next (indexAuxM k n))
      (fun _ => (remM n d).next fun r₀ =>
        (packM r₀).next fun r =>
        (timesM r d).next fun z =>
        (endM z true).next fun u =>
        (endM z false).next fun v =>
        (combineM (· - ·) u v).next fun delta =>
        (indexAuxM k d r).next fun t => combineM (· - ·) delta t)

theorem indexAuxM_out (k : ℕ) (n d : UP α) :
    (indexAuxM k n d).out = indexAux k n d := by
  induction k generalizing n d with
  | zero => rfl
  | succ k ih =>
    simp [indexAuxM,indexAux,Meter.next,leadM_out,dropM_out,remM_out,timesM_out,ih]

def queryM (f g : UP α) : Meter (Branch α ℤ) :=
  (lengthM f).next fun k =>
    (derivM f).next fun d =>
      (timesM d g).next fun n => indexAuxM k n f

@[simp] theorem queryM_out (f g : UP α) : (queryM f g).out = rootQuery f g := by
  simp [queryM,Meter.next,rootQuery,lengthM_out,derivM_out,timesM_out,indexAuxM_out]

assert_kernel_only endM_out
assert_kernel_only supportM_out
assert_kernel_only queryM_out
end TetraStereo.Combinatorics.Universal.Work
