import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.UniversalPolyRem

/-!
# Metered operations on polynomial coefficient lists

Expression constructors allocate shared nodes. Passing a coefficient
copies a reference, and no operation here compares or evaluates
coefficient trees. Every recursive descent through a list is charged.
Bounds depend on written lengths, including trailing zeroes.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
variable {α : Type}

def lengthM : UP α → Meter ℕ
  | [] => unitOp 0
  | _::p => (lengthM p).localOp Nat.succ

def dropM : UP α → Meter (UP α)
  | [] => unitOp []
  | [_] => unitOp []
  | a::b::p => (dropM (b::p)).localOp (a::·)

def leadM : UP α → Meter (Expr α)
  | [] => unitOp 0
  | [a] => unitOp a
  | _::b::p => (leadM (b::p)).localOp id

def plusM : UP α → UP α → Meter (UP α)
  | [], q => unitOp q
  | a::p, [] => unitOp (a::p)
  | a::p, b::q => (plusM p q).localOp ((a+b)::·)

def scaleM (a : Expr α) : UP α → Meter (UP α)
  | [] => unitOp []
  | b::p => (scaleM a p).localOp ((a*b)::·)

def minusM (p q : UP α) := (scaleM (-1) q).next (plusM p)

def timesM : UP α → UP α → Meter (UP α)
  | [], _ => unitOp []
  | a::p, q =>
    ((scaleM a q).both (timesM p q) fun x y => (x,0::y)).next
      (fun z => plusM z.1 z.2)

def derivFromM : ℕ → UP α → Meter (UP α)
  | _, [] => unitOp []
  | n, a::p => (derivFromM (n+1) p).localOp ((Expr.rat n * a)::·)

def derivM (p : UP α) := (derivFromM 1 p.tail).localOp id

def shiftM : ℕ → UP α → Meter (UP α)
  | 0, p => unitOp p
  | k+1, p => (shiftM k p).localOp (0::·)

theorem lengthM_out (p : UP α) : (lengthM p).out = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg Nat.succ ih

theorem lengthM_steps (p : UP α) : (lengthM p).steps = p.length+1 := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg Nat.succ ih

theorem dropM_out (p : UP α) : (dropM p).out = p.dropLast := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => exact congrArg (a::·) ih

theorem dropM_bound (p : UP α) : (dropM p).steps ≤ p.length+1 := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    cases p with
    | nil => exact Nat.le_succ 1
    | cons b p => exact Nat.succ_le_succ ih

theorem leadM_out (p : UP α) : (leadM p).out = UP.lead p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simpa [leadM,UP.lead,Meter.localOp] using ih

theorem leadM_bound (p : UP α) : (leadM p).steps ≤ p.length+1 := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    cases p with
    | nil => exact Nat.le_succ 1
    | cons b p => exact Nat.succ_le_succ ih

theorem plusM_out (p q : UP α) : (plusM p q).out = UP.plus p q := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q => exact congrArg ((a+b)::·) (ih q)

theorem plusM_bound (p q : UP α) : (plusM p q).steps ≤ p.length+1 := by
  induction p generalizing q with
  | nil => exact le_rfl
  | cons a p ih =>
    cases q with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons b q => exact Nat.succ_le_succ (ih q)

theorem scaleM_out (a : Expr α) (p : UP α) : (scaleM a p).out = UP.scale a p := by
  induction p with
  | nil => rfl
  | cons b p ih => exact congrArg ((a*b)::·) ih

theorem scaleM_bound (a : Expr α) (p : UP α) : (scaleM a p).steps ≤ p.length+1 := by
  induction p with
  | nil => exact le_rfl
  | cons b p ih => exact Nat.succ_le_succ ih

theorem minusM_out (p q : UP α) : (minusM p q).out = UP.minus p q := by
  simp only [minusM,Meter.next,plusM_out,scaleM_out,UP.minus]

theorem minusM_bound (p q : UP α) : (minusM p q).steps ≤ p.length+q.length+3 := by
  simp only [minusM,Meter.next]
  have h := scaleM_bound (-1) q
  have g := plusM_bound p (scaleM (-1) q).out
  omega

theorem timesM_out (p q : UP α) : (timesM p q).out = UP.times p q := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [timesM,UP.times]
    simp only [Meter.next,Meter.both,plusM_out,scaleM_out,ih]

theorem timesM_bound (p q : UP α) : (timesM p q).steps ≤ 1+p.length*(2*q.length+4) := by
  induction p with
  | nil => simp [timesM,unitOp]
  | cons a p ih =>
    rw [timesM,List.length_cons,Nat.succ_mul]
    simp only [Meter.next,Meter.both,scaleM_out]
    have h := scaleM_bound a q
    have g := plusM_bound (UP.scale a q) (0::(timesM p q).out)
    rw [UP.scale_length] at g
    omega

theorem times_length (p q : UP α) : (UP.times p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [UP.times]
  | cons a p ih =>
    rw [UP.times,UP.plus_length,UP.scale_length,List.length_cons,List.length_cons]
    omega

theorem derivFromM_out (k : ℕ) (p : UP α) : (derivFromM k p).out = UP.derivFrom k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih => exact congrArg ((Expr.rat k * a)::·) (ih _)

theorem derivFromM_steps (k : ℕ) (p : UP α) : (derivFromM k p).steps = p.length+1 := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih => exact congrArg Nat.succ (ih _)

theorem derivM_out (p : UP α) : (derivM p).out = UP.deriv p := by
  simp only [derivM,Meter.localOp,id,derivFromM_out,UP.deriv]

theorem derivM_bound (p : UP α) : (derivM p).steps ≤ p.length+2 := by
  simp only [derivM,Meter.localOp,derivFromM_steps,List.length_tail]
  omega

theorem shiftM_out (k : ℕ) (p : UP α) : (shiftM k p).out = UP.shift k p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftM,Meter.localOp,UP.shift,List.replicate_succ,ih]

theorem shiftM_bound (k : ℕ) (p : UP α) : (shiftM k p).steps ≤ k+1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_succ ih

assert_kernel_only lengthM_out
assert_kernel_only lengthM_steps
assert_kernel_only dropM_out
assert_kernel_only dropM_bound
assert_kernel_only leadM_out
assert_kernel_only leadM_bound
assert_kernel_only plusM_out
assert_kernel_only plusM_bound
assert_kernel_only scaleM_out
assert_kernel_only scaleM_bound
assert_kernel_only minusM_out
assert_kernel_only minusM_bound
assert_kernel_only timesM_out
assert_kernel_only timesM_bound
assert_kernel_only times_length
assert_kernel_only derivM_out
assert_kernel_only derivM_bound
assert_kernel_only shiftM_out
assert_kernel_only shiftM_bound

end TetraStereo.Combinatorics.Universal.Work
