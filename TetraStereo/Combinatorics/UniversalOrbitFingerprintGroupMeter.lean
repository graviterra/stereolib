import TetraStereo.Combinatorics.UniversalOrbitFingerprintGroup
import TetraStereo.Combinatorics.UniversalOrbitPermCountTrim
import TetraStereo.Combinatorics.UniversalOrbitPermFormula

/-!
# Arithmetic work for distinct marked permutations and their shape rows

Keep the original swap words during duplicate detection. The equality
scan pays for two applications of a word at every site. Row generation
uses the surviving words directly, with a full swap evaluation at
every coordinate occurrence. Geometry values need no equality test.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint

open HexagonCage.Runtime Work UniversalStereo

private theorem trim_map {A B : Type} (f : A → B) (t : B → B → Bool) (xs : List A) :
    (trim (fun x y => t (f x) (f y)) xs).map f = trim t (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,trim,trim,← ih,List.any_map]
    simp only [Function.comp_def]
    split <;> rfl

private theorem constant_cells {A : Type} {xs : List A} {f : A → ℕ} {k : ℕ}
    (h : ∀ x ∈ xs, f x = k) : cells xs f = loop xs.length k := by
  rw [← cells_const xs k]
  unfold cells
  congr 2
  exact List.map_congr_left fun x hx => congrArg Nat.succ (h x hx)

variable {I : Type} [DecidableEq I] (atoms : List I) (m : Marking I)

def sameM (u v : SwapWord I) :=
  forAll atoms fun i => (evalSwapM i u).both (evalSwapM i v) fun x y => decide (x = y)

def sameCost (n : ℕ) := loop n (applyCost n + applyCost n + 1)

theorem sameM_out (u v : SwapWord I) :
    (sameM atoms u v).out = same atoms (asPermM u).out (asPermM v).out := by
  simp only [sameM,forAll,Meter.both,evalSwapM_out,same]

theorem sameM_steps {u v : SwapWord I}
    (hu : u.length = atoms.length) (hv : v.length = atoms.length) :
    (sameM atoms u v).steps = sameCost atoms.length := by
  simp only [sameM,forAll,Meter.both,evalSwapM_steps,hu,hv,cells_const,sameCost]

theorem distinct_steps (ws : List (SwapWord I)) (depth : ∀ w ∈ ws, w.length = atoms.length) :
    (trimM (sameM atoms) ws).steps = trimCost (same atoms) (fun _ _ => sameCost atoms.length)
      (ws.map fun w => (asPermM w).out) := by
  simp only [trimM_steps,sameM_out]
  induction ws with
  | nil => rfl
  | cons u ws ih =>
    have hu := depth u List.mem_cons_self
    have tail (v) (hv : v ∈ ws) := depth v (List.mem_cons_of_mem _ hv)
    rw [List.map_cons,trimCost,trimCost,ih tail,← trim_map,cells_const,List.length_map]
    congr 3
    exact constant_cells fun v hv => sameM_steps atoms hu (tail v (trim_sub _ _ hv))

def distinctM := (acceptedM atoms m).next (trimM (sameM atoms))

def distinctCost :=
  acceptedCost atoms.length +
    trimCost (same atoms) (fun _ _ => sameCost atoms.length) (perms atoms m) + 1

theorem distinctM_depth {w : SwapWord I} (hw : w ∈ (distinctM atoms m).out) :
    w.length = atoms.length := by
  simp only [distinctM,Meter.next,trimM_out] at hw
  exact acceptedM_depth atoms m (trim_sub _ _ hw)

theorem distinctM_out :
    (distinctM atoms m).out.map (fun w => (asPermM w).out) = group atoms m := by
  simp only [distinctM,Meter.next,trimM_out,sameM_out,trim_map,acceptedM_out,group]

theorem distinctM_length : (distinctM atoms m).out.length = (group atoms m).length := by
  rw [← distinctM_out,List.length_map]

theorem distinctM_steps : (distinctM atoms m).steps = distinctCost atoms m := by
  simp only [distinctM,Meter.next,acceptedM_steps,distinctCost]
  rw [distinct_steps atoms _ (fun _ hw => acceptedM_depth atoms m hw),acceptedM_out]

def groupM := (distinctM atoms m).next fun ws => emit ws asPermM

def groupCost := distinctCost atoms m + loop (group atoms m).length (atoms.length + 1) + 1

@[simp] theorem groupM_out : (groupM atoms m).out = group atoms m := distinctM_out atoms m

theorem groupM_steps : (groupM atoms m).steps = groupCost atoms m := by
  simp only [groupM,Meter.next,distinctM_steps,emit,asPermM_steps,groupCost,← distinctM_length]
  congr 2
  exact constant_cells fun _ hw => congrArg Nat.succ (distinctM_depth atoms m hw)

def entryM (w : SwapWord I) (e : Expr (XYZ I)) :=
  substEM (fun k => (evalSwapM k.1 w).localOp fun i => Expr.var (i,k.2)) e

theorem entryM_out (w : SwapWord I) (e : Expr (XYZ I)) :
    (entryM w e).out = e.rename (fun k => ((asPermM w).out k.1,k.2)) := by
  simp only [entryM,substEM_out,Meter.localOp,evalSwapM_out]
  induction e <;> simp_all only [Expr.rename,Join.substE]

theorem entryM_steps (w : SwapWord I) (e : Expr (XYZ I)) :
    (entryM w e).steps = exprNodes e + (Join.varsE e).length * applyCost w.length := by
  unfold entryM
  apply substEM_steps
  intro i
  simp only [Meter.localOp,evalSwapM_steps]

def rowsM :=
  ((distinctM atoms m).both (shapeM atoms) Prod.mk).next fun p =>
    emit p.1 fun w => emit p.2 (entryM w)

def rowCost :=
  cells (shape atoms) fun e => exprNodes e + (Join.varsE e).length * applyCost atoms.length

def rowsCost :=
  distinctCost atoms m + shapeCost atoms.length + 1 +
    loop (group atoms m).length (rowCost atoms) + 1

@[simp] theorem rowsM_out : (rowsM atoms m).out = rows atoms m := by
  simp only [rowsM,Meter.next,Meter.both,shapeM_out,emit,entryM_out,rows,
    ← distinctM_out,List.map_map,Function.comp_def]

theorem rowsM_steps : (rowsM atoms m).steps = rowsCost atoms m := by
  simp only [rowsM,Meter.next,Meter.both,shapeM_out,shapeM_steps,distinctM_steps,emit,
    entryM_steps,rowsCost,← distinctM_length]
  congr 2
  apply constant_cells
  intro w hw
  rw [distinctM_depth atoms m hw,rowCost]

assert_kernel_only sameM_out
assert_kernel_only sameM_steps
assert_kernel_only distinct_steps
assert_kernel_only distinctM_depth
assert_kernel_only distinctM_out
assert_kernel_only distinctM_length
assert_kernel_only distinctM_steps
assert_kernel_only groupM_out
assert_kernel_only groupM_steps
assert_kernel_only entryM_out
assert_kernel_only entryM_steps
assert_kernel_only rowsM_out
assert_kernel_only rowsM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
