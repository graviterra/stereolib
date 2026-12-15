import TetraStereo.Combinatorics.UniversalOrbitGeometrySignMatrix
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Arithmetic RAM matrix construction and closure

A vector tabulation charges one loop for computing metered entries and
a second for taking their values. For a single table update we allow
copying both the changed row and the outer vector. A comparison, a
fixed number of indexed reads and arithmetic on boundedly many indices
are local operations. The row callbacks here inspect two Boolean flags.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
open HexagonCage.Runtime UniversalStereo.Gauge

variable {A B : Type} {n : ℕ}

def vectorM (n : ℕ) (f : Fin n → Meter A) : Meter (Vector A n) :=
  let a := Vector.ofFn f
  ⟨a.map Meter.out,cells (List.finRange n) (fun i => a[i.val].steps) + loop n 1⟩

theorem vectorM_out (f : Fin n → Meter A) :
    (vectorM n f).out = Vector.ofFn (fun i => (f i).out) := by
  apply Vector.ext
  intro i hi
  simp [vectorM]

def tabCost (n fee : ℕ) := loop n fee + loop n 1

theorem vectorM_steps (f : Fin n → Meter A) (fee : ℕ) (h : ∀ i, (f i).steps = fee) :
    (vectorM n f).steps = tabCost n fee := by
  simp [vectorM,h,tabCost]

def foldM (step : A → B → Meter A) : A → List B → Meter A
  | a,[] => unitOp a
  | a,b::bs => (step a b).next fun x => foldM step x bs

theorem foldM_out (s : A → B → Meter A) (f : A → B → A)
    (h : ∀ a b, (s a b).out = f a b) (a : A) (bs : List B) :
    (foldM s a bs).out = bs.foldl f a := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [foldM,Meter.next,ih,h,List.foldl_cons]

theorem foldM_steps (s : A → B → Meter A) (k : ℕ) (h : ∀ a b, (s a b).steps = k)
    (a : A) (bs : List B) : (foldM s a bs).steps = loop bs.length k := by
  induction bs generalizing a with
  | nil => simp [foldM,unitOp,loop]
  | cons b bs ih =>
    simp only [foldM,Meter.next,ih,h,List.length_cons,loop]
    ring

abbrev Board (n : ℕ) := Table n ℕ
abbrev Sample (n : ℕ) := Reading (Fin n) ℕ

def clearM (n : ℕ) : Meter (Board n) :=
  vectorM (2*n) fun _ => vectorM (2*n) fun _ => unitOp 0

def boardCost (n : ℕ) := tabCost (2*n) (tabCost (2*n) 1)

theorem clearM_out (n : ℕ) : (clearM n).out = material (fun _ _ => 0) := by
  simp only [clearM,vectorM_out,unitOp,material]

theorem clearM_steps (n : ℕ) : (clearM n).steps = boardCost n := by
  apply vectorM_steps
  intro i
  exact vectorM_steps _ _ (fun _ => rfl)

def markM (T : Board n) (i j : Lit (Fin n)) (w : ℕ) : Meter (Board n) :=
  ⟨mark ops T i j w,loop (2*n) 1 + loop (2*n) 1 + 1⟩

def recordM (T : Board n) (b : Ban (Fin n) ℕ) :=
  (markM T b.u (opp b.v) b.w).next fun A => markM A b.v (opp b.u) b.w

def recordCost (n : ℕ) := 2*(loop (2*n) 1 + loop (2*n) 1 + 1) + 1

theorem recordM_out (T : Board n) (b : Ban (Fin n) ℕ) :
    (recordM T b).out = record ops T b := rfl

theorem recordM_steps (T : Board n) (b : Ban (Fin n) ℕ) :
    (recordM T b).steps = recordCost n := by
  simp only [recordM,Meter.next,markM,recordCost]
  ring

def bansM (rs : List (Sample n)) := concatMap rs fun r => unitOp r.bans

theorem bansM_length (rs : List (Sample n)) : (bansM rs).out.length = 4*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (r.bans ++ (bansM rs).out).length = _
    rw [List.length_append,ih,List.length_cons,show r.bans.length = 4 from rfl]
    ring

theorem bansM_steps (rs : List (Sample n)) : (bansM rs).steps = loop rs.length 5 :=
  cells_const rs 5

def loadM (rs : List (Sample n)) :=
  ((clearM n).both (bansM rs) Prod.mk).next fun p => foldM recordM p.1 p.2

def loadCost (n k : ℕ) := boardCost n + loop k 5 + 1 + loop (4*k) (recordCost n) + 1

theorem loadM_out (rs : List (Sample n)) :
    (loadM rs).out = loadTable ops (rs.flatMap Reading.bans) := by
  simp only [loadM,Meter.next,Meter.both,clearM_out,foldM_out _ _ recordM_out]
  rfl

theorem loadM_steps (rs : List (Sample n)) : (loadM rs).steps = loadCost n rs.length := by
  simp only [loadM,Meter.next,Meter.both,clearM_steps,bansM_steps,
    foldM_steps _ _ recordM_steps,bansM_length,loadCost]

def pivotM (T : Board n) (k : Lit (Fin n)) :=
  vectorM (2*n) fun i => vectorM (2*n) fun j =>
    unitOp (pivot ops (atCell T) k (literal i) (literal j))

theorem pivotM_out (T : Board n) (k : Lit (Fin n)) : (pivotM T k).out = sweep ops T k := by
  simp only [pivotM,vectorM_out,unitOp,sweep,material]

theorem pivotM_steps (T : Board n) (k : Lit (Fin n)) : (pivotM T k).steps = boardCost n := by
  apply vectorM_steps
  intro i
  exact vectorM_steps _ _ (fun _ => rfl)

def computeM (rs : List (Sample n)) (ls : List (Lit (Fin n))) :=
  (loadM rs).next fun T => foldM pivotM T ls

def computeCost (n k : ℕ) := loadCost n k + loop (2*n) (boardCost n) + 1

theorem computeM_out (rs : List (Sample n)) :
    (computeM rs (literals n)).out = compute ops rs := by
  simp only [computeM,Meter.next,loadM_out,foldM_out _ _ pivotM_out,compute]

theorem computeM_steps (rs : List (Sample n)) :
    (computeM rs (literals n)).steps = computeCost n rs.length := by
  simp only [computeM,Meter.next,loadM_steps,foldM_steps _ _ pivotM_steps,count_literals,computeCost]

assert_kernel_only vectorM_out
assert_kernel_only vectorM_steps
assert_kernel_only foldM_out
assert_kernel_only foldM_steps
assert_kernel_only clearM_out
assert_kernel_only clearM_steps
assert_kernel_only recordM_out
assert_kernel_only recordM_steps
assert_kernel_only bansM_length
assert_kernel_only bansM_steps
assert_kernel_only loadM_out
assert_kernel_only loadM_steps
assert_kernel_only pivotM_out
assert_kernel_only pivotM_steps
assert_kernel_only computeM_out
assert_kernel_only computeM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
