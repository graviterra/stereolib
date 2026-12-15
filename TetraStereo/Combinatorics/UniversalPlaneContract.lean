import TetraStereo.Combinatorics.UniversalContactParityStep

/-!
# Contract binary permissions before testing the remaining constraints

Every edge has a flag for equal signs and one for different signs.
The contraction returns the full table of representative labels and
relative signs, together with a consistency flag. Any remaining test
can therefore be applied after expanding representative assignments.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open HexagonCage.Runtime Universal.Flip.Fan

structure Edge (I : Type) where
  i : I
  j : I
  same : Bool
  diff : Bool
  deriving DecidableEq, Repr

variable {I : Type}

def Edge.Allows (e : Edge I) (f : I → Bool) : Prop :=
  (if f e.i == f e.j then e.same else e.diff) = true

variable [DecidableEq I]

private def walkM : Parity.Rows I → List (Edge I) → Meter (Bool × Parity.Rows I)
  | t, [] => unitOp (true, t)
  | t, e::es =>
    (unitOp e.i).next fun i =>
    (unitOp e.j).next fun j =>
    (unitOp e.same).next fun a =>
    (unitOp e.diff).next fun b =>
    (Parity.stepM t i j a b).next fun u =>
      (walkM u.2 es).localOp fun v => (u.1 && v.1, v.2)

def reduceM (xs : List I) (es : List (Edge I)) : Meter (Bool × Parity.Rows I) :=
  (Parity.start xs).next fun t => walkM t es

private theorem walkM_iff (t : Parity.Rows I) (es : List (Edge I))
    (cov : Parity.Covers t) (R : (I → Bool) → Prop) :
    (walkM t es).out.1 = true ∧ (∃ g, R (Parity.paint (walkM t es).out.2 g)) ↔
      ∃ g, (∀ e ∈ es, e.Allows (Parity.paint t g)) ∧ R (Parity.paint t g) := by
  induction es generalizing t with
  | nil => simp [walkM, unitOp]
  | cons e es ih =>
    simp only [walkM, Meter.next, Meter.localOp, unitOp, Bool.and_eq_true,
      List.forall_mem_cons, and_assoc]
    rw [ih _ (Parity.stepM_covers cov _ _ _ _)]
    exact Parity.stepM_iff cov e.i e.j e.same e.diff (fun f => (∀ x ∈ es, x.Allows f) ∧ R f)

theorem reduceM_iff (xs : List I) (es : List (Edge I)) (full : ∀ i, i ∈ xs)
    (R : (I → Bool) → Prop) :
    (reduceM xs es).out.1 = true ∧ (∃ g, R (Parity.paint (reduceM xs es).out.2 g)) ↔
      ∃ f, (∀ e ∈ es, e.Allows f) ∧ R f := by
  simpa only [reduceM, Meter.next, Parity.start_paint] using
    walkM_iff _ es (Parity.start_covers full) R

private theorem walkM_covers (t : Parity.Rows I) (es : List (Edge I))
    (cov : Parity.Covers t) : Parity.Covers (walkM t es).out.2 := by
  induction es generalizing t with
  | nil => exact cov
  | cons e es ih =>
    exact ih _ (Parity.stepM_covers cov e.i e.j e.same e.diff)

theorem reduceM_covers (xs : List I) (es : List (Edge I)) (full : ∀ i, i ∈ xs) :
    Parity.Covers (reduceM xs es).out.2 :=
  walkM_covers _ es (Parity.start_covers full)

private theorem walkM_length (t : Parity.Rows I) (es : List (Edge I)) :
    (walkM t es).out.2.length = t.length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [walkM, Meter.next, Meter.localOp, unitOp, ih, Parity.stepM_length]

theorem reduceM_length (xs : List I) (es : List (Edge I)) :
    (reduceM xs es).out.2.length = xs.length := by
  simp only [reduceM, Meter.next, walkM_length, Parity.start_length]

private theorem walkM_steps (t : Parity.Rows I) (es : List (Edge I)) :
    (walkM t es).steps = 1 + es.length*(10*t.length + 28) := by
  induction es generalizing t with
  | nil => simp [walkM, unitOp]
  | cons e es ih =>
    simp only [walkM, Meter.next, Meter.localOp, unitOp, Parity.stepM_steps, ih,
      Parity.stepM_length, List.length_cons, Nat.succ_mul]
    omega

theorem reduceM_steps (xs : List I) (es : List (Edge I)) :
    (reduceM xs es).steps = 2*xs.length + 3 + es.length*(10*xs.length + 28) := by
  simp only [reduceM, Meter.next, Parity.start_steps, walkM_steps, Parity.start_length]
  omega

assert_kernel_only reduceM_iff
assert_kernel_only reduceM_covers
assert_kernel_only reduceM_length
assert_kernel_only reduceM_steps

end TetraStereo.Combinatorics.UniversalStereo.Plane
