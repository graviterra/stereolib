import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# An eager arithmetic RAM cost semantics

Each leaf is a fixed-arity local test or update. A RAM word stores a
label, a reference, a counter or an exact rational. The local routines
used below have fixed straight-line arithmetic size independent of the
input (e.g. one segment test). Each combination costs one control step.
Every traversal charges its final empty test and one step per visited
cell in addition to the cost of its body. Finite quantification enumerates
the whole domain in this implementation. For short-circuit operations
the result is unchanged and the cost includes even the skipped suffix.

This is an explicit evaluation strategy with the same output as the
solver. It does not use reduction counts of Lean's kernel or evaluator.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

structure Meter (α : Type) where
  out : α
  steps : ℕ

variable {A B C : Type}

def unitOp (x : A) : Meter A := ⟨x,1⟩

def Meter.localOp (x : Meter A) (f : A → B) : Meter B :=
  ⟨f x.out, x.steps + 1⟩

def Meter.next (x : Meter A) (f : A → Meter B) : Meter B :=
  let z := f x.out
  ⟨z.out,x.steps + z.steps + 1⟩

def Meter.both (x : Meter A) (y : Meter B) (f : A → B → C) : Meter C :=
  ⟨f x.out y.out,x.steps + y.steps + 1⟩

def Meter.and (x y : Meter Bool) := x.both y (· && ·)
def Meter.or (x y : Meter Bool) := x.both y (· || ·)

def cells (xs : List A) (f : A → ℕ) : ℕ :=
  1 + (xs.map (fun x => f x + 1)).sum

def loop (n k : ℕ) := 1 + n * (k + 1)

theorem cells_le {xs : List A} {f : A → ℕ} {n k : ℕ} (len : xs.length ≤ n)
    (h : ∀ x ∈ xs, f x ≤ k) : cells xs f ≤ loop n k := by
  have ht : (xs.map (fun x => f x + 1)).sum ≤ xs.length * (k + 1) := by
    clear len
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, Nat.succ_mul, List.map_cons,List.sum_cons,add_comm (f x + 1)]
      exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
        (Nat.succ_le_succ (h x (by simp)))
  exact Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_right _ len)) _

@[simp] theorem cells_const (xs : List A) (k : ℕ) :
    cells xs (fun _ => k) = loop xs.length k := by
  unfold cells loop
  congr 1
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul,List.map_cons,List.sum_cons,ih,add_comm]

@[gcongr] theorem loop_mono {n m k j : ℕ} (hn : n ≤ m) (hk : k ≤ j) :
    loop n k ≤ loop m j := by unfold loop; gcongr

def every (A : Type) [Fintype A] (f : A → Meter Bool) : Meter Bool :=
  ⟨decide (∀ x, (f x).out = true),1 + ∑ x, ((f x).steps + 1)⟩

def someOf (A : Type) [Fintype A] (f : A → Meter Bool) : Meter Bool :=
  ⟨decide (∃ x, (f x).out = true),1 + ∑ x, ((f x).steps + 1)⟩

def forAll (xs : List A) (f : A → Meter Bool) : Meter Bool :=
  ⟨xs.all (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

def forAny (xs : List A) (f : A → Meter Bool) : Meter Bool :=
  ⟨xs.any (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

def first (xs : List A) (f : A → Meter Bool) : Meter (Option A) :=
  ⟨xs.find? (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

def emit (xs : List A) (f : A → Meter B) : Meter (List B) :=
  ⟨xs.map (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

def select (xs : List A) (f : A → Meter Bool) : Meter (List A) :=
  ⟨xs.filter (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

/-- Each output cell of each inner traversal is charged once more for
concatenation to the suffix. -/
def concatMap (xs : List A) (f : A → Meter (List B)) : Meter (List B) :=
  ⟨xs.flatMap (fun x => (f x).out),
    cells xs (fun x => (f x).steps + (f x).out.length)⟩

def append (x y : Meter (List A)) : Meter (List A) :=
  ⟨x.out ++ y.out,x.steps + y.steps + x.out.length + 1⟩

theorem concat_length {xs : List A} {f : A → List B} {m n : ℕ}
    (hx : xs.length ≤ m) (hf : ∀ x, (f x).length ≤ n) :
    (xs.flatMap f).length ≤ m*n := by
  apply le_trans _ (Nat.mul_le_mul_right n hx)
  clear hx
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (hf _)

assert_kernel_only cells_le
assert_kernel_only concat_length

end TetraStereo.Combinatorics.HexagonCage.Runtime
