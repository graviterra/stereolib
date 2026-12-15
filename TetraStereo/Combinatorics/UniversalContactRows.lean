import TetraStereo.Combinatorics.UniversalContactParity

/-!
# Retaining all parity solutions after the edge scan

The table carries one representative and one offset for each supplied
vertex. A successful scan lets the caller choose the representative
bits freely. Every choice gives a legal assignment and every legal
assignment arises this way. In particular, zero representative bits
give a witness with no further search.

The eager arithmetic meter charges two additional steps per edge
relative to the Boolean scan, for a continuation and a result pair.
The count covers production of the table. Looking up one of its rows
is a separate operation, measured by `Parity.readM_steps`.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime

variable {J E : Type} [DecidableEq J]

namespace Parity

def scanRowsM (i j : E → J) (allow : E → Bool → Meter Bool) :
    Rows J → List E → Meter (Bool × Rows J)
  | t, [] => unitOp (true,t)
  | t, e::es =>
    (unitOp (i e)).next fun x =>
    (unitOp (j e)).next fun y =>
    (allow e true).next fun a =>
    (allow e false).next fun b =>
    (stepM t x y a b).next fun z =>
    (scanRowsM i j allow z.2 es).next fun w =>
      (unitOp (z.1 && w.1)).localOp fun ok => (ok,w.2)

variable (i j : E → J) (allow : E → Bool → Meter Bool) (t : Rows J) (es : List E)

theorem scanRowsM_steps :
    (scanRowsM i j allow t es).steps =
      1 + es.length*(10*t.length+28) +
        (es.map fun e => (allow e true).steps + (allow e false).steps).sum := by
  induction es generalizing t with
  | nil => simp [scanRowsM,unitOp]
  | cons e es ih =>
    simp only [scanRowsM,Meter.next,Meter.localOp,unitOp,stepM_steps,ih,stepM_length,
      List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

theorem scanRowsM_length : (scanRowsM i j allow t es).out.2.length = t.length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [scanRowsM,Meter.next,Meter.localOp,unitOp,ih,stepM_length]

theorem scanRowsM_covers (cov : Covers t) : Covers (scanRowsM i j allow t es).out.2 := by
  induction es generalizing t with
  | nil => exact cov
  | cons e es ih =>
    simp only [scanRowsM,Meter.next,Meter.localOp,unitOp]
    exact ih _ (stepM_covers cov _ _ _ _)

theorem scanRowsM_flag :
    (scanRowsM i j allow t es).out.1 = (scanM i j allow t es).out := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [scanRowsM,scanM,Meter.next,Meter.localOp,unitOp,ih]

private theorem pick (f : Bool → Meter Bool) (x y : Bool) :
    (if x == y then (f true).out else (f false).out) = (f (x == y)).out := by
  cases x <;> cases y <;> rfl

theorem scanRowsM_iff (cov : Covers t) (R : (J → Bool) → Prop) :
    (scanRowsM i j allow t es).out.1 = true ∧
      (∃ g, R (paint (scanRowsM i j allow t es).out.2 g)) ↔
    ∃ g, (∀ e ∈ es, (allow e (paint t g (i e) == paint t g (j e))).out = true) ∧
      R (paint t g) := by
  induction es generalizing t with
  | nil => simp [scanRowsM,unitOp]
  | cons e es ih =>
    simp only [scanRowsM,Meter.next,Meter.localOp,unitOp,Bool.and_eq_true,
      List.forall_mem_cons,and_assoc]
    rw [ih _ (stepM_covers cov _ _ _ _)]
    have h := stepM_iff cov (i e) (j e) (allow e true).out (allow e false).out
      (fun b => (∀ v ∈ es, (allow v (b (i v) == b (j v))).out = true) ∧ R b)
    simpa only [pick] using h

end Parity

open Parity

variable (xs : List J) (es : List E) (i j : E → J) (allow : E → Bool → Meter Bool)

def rowsM : Meter (Bool × Rows J) :=
  (start xs).next fun t => scanRowsM i j allow t es

theorem rowsM_steps :
    (rowsM xs es i j allow).steps =
      2*xs.length+3 + es.length*(10*xs.length+28) +
        (es.map fun e => (allow e true).steps + (allow e false).steps).sum := by
  simp only [rowsM,Meter.next,start_steps,scanRowsM_steps,start_length]
  omega

theorem rowsM_length : (rowsM xs es i j allow).out.2.length = xs.length := by
  simp only [rowsM,Meter.next,scanRowsM_length,start_length]

theorem rowsM_flag : (rowsM xs es i j allow).out.1 = (parityWithM xs es i j allow).out :=
  scanRowsM_flag i j allow (start xs).out es

variable (full : ∀ x, x ∈ xs)
include full

theorem rowsM_covers : Covers (rowsM xs es i j allow).out.2 :=
  scanRowsM_covers i j allow (start xs).out es (start_covers full)

theorem rowsM_iff (R : (J → Bool) → Prop) :
    (rowsM xs es i j allow).out.1 = true ∧
      (∃ g, R (paint (rowsM xs es i j allow).out.2 g)) ↔
    ∃ b : J → Bool, (∀ e ∈ es, (allow e (b (i e) == b (j e))).out = true) ∧ R b := by
  simp only [rowsM,Meter.next,scanRowsM_iff _ _ _ _ _ (start_covers full),start_paint]

theorem rowsM_solution (b : J → Bool) :
    (rowsM xs es i j allow).out.1 = true ∧
      (∃ g, paint (rowsM xs es i j allow).out.2 g = b) ↔
    ∀ e ∈ es, (allow e (b (i e) == b (j e))).out = true := by
  simpa using rowsM_iff xs es i j allow full (fun c => c = b)

theorem rowsM_paint (ok : (rowsM xs es i j allow).out.1 = true) (g : J → Bool) :
    let b := paint (rowsM xs es i j allow).out.2 g
    ∀ e ∈ es, (allow e (b (i e) == b (j e))).out = true :=
  (rowsM_solution xs es i j allow full _).mp ⟨ok,g,rfl⟩

theorem rowsM_witness (ok : (rowsM xs es i j allow).out.1 = true) :
    let b := paint (rowsM xs es i j allow).out.2 (fun _ => false)
    ∀ e ∈ es, (allow e (b (i e) == b (j e))).out = true :=
  rowsM_paint xs es i j allow full ok (fun _ => false)

assert_kernel_only rowsM_steps
assert_kernel_only rowsM_length
assert_kernel_only rowsM_flag
assert_kernel_only rowsM_covers
assert_kernel_only rowsM_iff
assert_kernel_only rowsM_solution
assert_kernel_only rowsM_paint
assert_kernel_only rowsM_witness

end TetraStereo.Combinatorics.Universal.Flip.Fan
