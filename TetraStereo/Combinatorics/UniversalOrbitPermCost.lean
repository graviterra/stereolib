import TetraStereo.Combinatorics.UniversalOrbitPerm
import TetraStereo.Combinatorics.HexagonRuntimeMeter
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Arithmetic RAM cost of marked graph symmetry enumeration

Generate one word of transpositions per branch. A word of length n
takes n swaps to apply, including identity swaps. Test each word on
the full vertex and ordered pair tables, with fixed cost for each
table access and comparison. Build the equivalence as a chain of
closures even for rejected words. The meter counts these operations
and list traversal, assuming word-sized labels, colors and references.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit

open HexagonCage.Runtime

variable {I : Type}

/-- A list of swaps applied from the tail towards the head. -/
abbrev SwapWord (I : Type) := List (I × I)

def wordsM : List I → Meter (List (SwapWord I))
  | [] => unitOp [[]]
  | x::xs => (wordsM xs).next fun ws =>
    concatMap (x::xs) fun y => emit ws fun w => unitOp ((x,y)::w)

def wordsCost : ℕ → ℕ
  | 0 => 1
  | n+1 => wordsCost n + loop (n+1) (loop n.factorial 1 + n.factorial) + 1

theorem wordsM_length (atoms : List I) :
    (wordsM atoms).out.length = atoms.length.factorial := by
  induction atoms with
  | nil => rfl
  | cons x xs ih =>
    simp only [wordsM,Meter.next,concatMap,emit,unitOp,List.length_flatMap,
      List.length_map,ih,List.length_cons,Nat.factorial_succ]
    simp [Nat.succ_mul,add_comm]

theorem wordsM_depth {atoms : List I} {w : SwapWord I} (h : w ∈ (wordsM atoms).out) :
    w.length = atoms.length := by
  induction atoms generalizing w with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    rfl
  | cons x xs ih =>
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    exact congrArg Nat.succ (ih hu)

theorem wordsM_steps (atoms : List I) : (wordsM atoms).steps = wordsCost atoms.length := by
  induction atoms with
  | nil => rfl
  | cons x xs ih =>
    simp only [wordsM,Meter.next,concatMap,emit,unitOp,List.length_map,wordsM_length,
      cells_const,List.length_cons,wordsCost,ih]

def applyCost (n : ℕ) := 3*n + 1

variable [DecidableEq I]

def asPermM : SwapWord I → Meter (Equiv.Perm I)
  | [] => unitOp (Equiv.refl I)
  | (x,y)::w => (asPermM w).localOp fun π => π.trans (Equiv.swap x y)

def evalSwapM (i : I) : SwapWord I → Meter I
  | [] => unitOp i
  | (x,y)::w => (evalSwapM i w).next fun j =>
    (unitOp (decide (j = x),decide (j = y))).localOp
      fun ab => if ab.1 then y else if ab.2 then x else j

theorem asPermM_steps (w : SwapWord I) : (asPermM w).steps = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons p w ih => simp only [asPermM,Meter.localOp,ih,List.length_cons]

theorem evalSwapM_out (i : I) (w : SwapWord I) :
    (evalSwapM i w).out = (asPermM w).out i := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp [evalSwapM,Meter.next,Meter.localOp,unitOp,asPermM,ih,Equiv.swap_apply_def]

theorem evalSwapM_steps (i : I) (w : SwapWord I) :
    (evalSwapM i w).steps = applyCost w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [evalSwapM,Meter.next,Meter.localOp,unitOp,ih,applyCost,List.length_cons]
    omega

theorem wordsM_out (atoms : List I) :
    (wordsM atoms).out.map (fun w => (asPermM w).out) = allPerms atoms := by
  induction atoms with
  | nil => rfl
  | cons x xs ih =>
    simp only [wordsM,Meter.next,concatMap,emit,unitOp,List.map_flatMap,List.map_map,
      Function.comp_def,asPermM,Meter.localOp,allPerms,← ih]

theorem allPerms_length (atoms : List I) :
    (allPerms atoms).length = atoms.length.factorial := by
  rw [← wordsM_out,List.length_map,wordsM_length]

theorem perms_length_le (atoms : List I) (m : Marking I) :
    (perms atoms m).length ≤ atoms.length.factorial := by
  rw [← allPerms_length atoms]
  exact List.length_filter_le _ _

theorem perms_eval {atoms : List I} {m : Marking I} {π : Equiv.Perm I}
    (h : π ∈ perms atoms m) :
    ∃ w : SwapWord I, ∀ i,
      (evalSwapM i w).out = π i ∧ (evalSwapM i w).steps = applyCost atoms.length := by
  have mem := (List.mem_filter.mp h).1
  rw [← wordsM_out] at mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  exact ⟨w,fun i => ⟨evalSwapM_out i w,by rw [evalSwapM_steps,wordsM_depth hw]⟩⟩

assert_kernel_only wordsM_length
assert_kernel_only wordsM_depth
assert_kernel_only wordsM_steps
assert_kernel_only asPermM_steps
assert_kernel_only evalSwapM_out
assert_kernel_only evalSwapM_steps
assert_kernel_only wordsM_out
assert_kernel_only allPerms_length
assert_kernel_only perms_length_le
assert_kernel_only perms_eval

variable (atoms : List I) (m : Marking I)

def preservesM (w : SwapWord I) : Meter Bool :=
  forAll atoms fun i =>
    ((evalSwapM i w).localOp fun a => m.kind a == m.kind i).and
      (forAll atoms fun j => (evalSwapM i w).both (evalSwapM j w)
        fun a b => m.bond a b == m.bond i j)

def preservesCost (n : ℕ) :=
  loop n (applyCost n + 1 + loop n (applyCost n + applyCost n + 1) + 1)

theorem preservesM_out (w : SwapWord I) :
    (preservesM atoms m w).out = preserves atoms m (asPermM w).out := by
  simp only [preservesM,preserves,forAll,Meter.and,Meter.both,Meter.localOp,evalSwapM_out]

theorem preservesM_steps {w : SwapWord I} (hw : w.length = atoms.length) :
    (preservesM atoms m w).steps = preservesCost atoms.length := by
  simp only [preservesM,preservesCost,forAll,Meter.and,Meter.both,Meter.localOp,
    evalSwapM_steps,hw,cells_const]

def collectM : List (SwapWord I) → Meter (List (Equiv.Perm I))
  | [] => unitOp []
  | w::ws =>
    ((preservesM atoms m w).both (asPermM w) Prod.mk).both (collectM ws)
      fun p tail => if p.1 then p.2::tail else tail

theorem collectM_out (ws : List (SwapWord I)) :
    (collectM atoms m ws).out =
      (ws.map fun w => (asPermM w).out).filter (preserves atoms m) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [collectM,Meter.both,preservesM_out,ih,List.map_cons,List.filter_cons]

theorem collectM_steps (ws : List (SwapWord I)) (h : ∀ w ∈ ws, w.length = atoms.length) :
    (collectM atoms m ws).steps =
      loop ws.length (preservesCost atoms.length + (atoms.length+1) + 1) := by
  induction ws with
  | nil => simp [collectM,unitOp,loop]
  | cons w ws ih =>
    have hw := h w (by simp)
    rw [collectM,Meter.both,Meter.both]
    simp only [preservesM_steps atoms m hw,asPermM_steps,hw,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),List.length_cons,loop,Nat.succ_mul]
    omega

def permsM := (wordsM atoms).next (collectM atoms m)

def permsCost (n : ℕ) :=
  wordsCost n + loop n.factorial (preservesCost n + (n+1) + 1) + 1

@[simp] theorem permsM_out : (permsM atoms m).out = perms atoms m := by
  simp only [permsM,perms,Meter.next,collectM_out,wordsM_out]

theorem permsM_steps : (permsM atoms m).steps = permsCost atoms.length := by
  simp only [permsM,Meter.next,wordsM_steps,
    collectM_steps atoms m _ (fun _ h => wordsM_depth h),wordsM_length,permsCost]

assert_kernel_only preservesM_out
assert_kernel_only preservesM_steps
assert_kernel_only collectM_out
assert_kernel_only collectM_steps
assert_kernel_only permsM_out
assert_kernel_only permsM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit
