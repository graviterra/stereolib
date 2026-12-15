import TetraStereo.Combinatorics.UniversalContactSimpleList
import TetraStereo.Combinatorics.UniversalContactSolve

/-!
# A strict upper cutoff for distinct-tip solutions

Keep the greatest event strictly below the supplied cutoff T,
starting at l. Including events for nonpositive contact bounds is harmless
for this one-sided estimate. Each of the two updates per edge costs
ten steps for the event, two comparisons, two selections and one bind.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonCage.Runtime

variable {J E : Type} (D : Data J E) (T : ℚ)

private def considerM (e : E) (w r : ℚ) : Meter ℚ :=
  (eventM (D.k (D.i e)) (D.k (D.j e)) w).next fun u =>
    ((unitOp (decide (r ≤ u))).localOp fun up => if up then u else r).both
      (unitOp (decide (u < T))) fun m ok => if ok then m else r

private def predScan : List E → Meter ℚ
  | [] => unitOp D.l
  | e :: es => (predScan es).next fun r =>
    (D.considerM T e (D.lo e) r).next (D.considerM T e (D.hi e))

def predM : Meter ℚ := D.predScan T D.es

theorem predM_steps : (D.predM T).steps = D.es.length * 32 + 1 := by
  suffices h : ∀ es, (D.predScan T es).steps = es.length * 32 + 1 from h D.es
  intro es
  induction es with
  | nil => simp [predScan,unitOp]
  | cons e es ih =>
    simp only [predScan,Meter.next,considerM,Meter.localOp,Meter.both,unitOp,eventM_steps,
      ih,List.length_cons]
    ring

private theorem consider_out (e : E) (w r : ℚ) :
    let u := (eventM (D.k (D.i e)) (D.k (D.j e)) w).out
    (D.considerM T e w r).out = if u < T then max r u else r := by
  simp [considerM,Meter.next,Meter.localOp,Meter.both,unitOp,max_def]

private theorem consider_lt (e : E) (w r : ℚ) (hr : r < T) :
    (D.considerM T e w r).out < T := by
  rw [consider_out]
  split
  · exact max_lt hr ‹_›
  exact hr

theorem predM_lt {T : ℚ} (lt : (D.l:ℝ) < T) : ((D.predM T).out:ℝ) < T := by
  apply Rat.cast_lt.mpr
  suffices h : ∀ es, (D.predScan T es).out < T from h D.es
  intro es
  induction es with
  | nil => exact Rat.cast_lt.mp lt
  | cons e es ih =>
    rw [predScan,Meter.next,Meter.next]
    exact D.consider_lt T e _ _ (D.consider_lt T e _ _ ih)

private theorem consider_le_iff (e : E) (w r z : ℚ) :
    let u := (eventM (D.k (D.i e)) (D.k (D.j e)) w).out
    (D.considerM T e w r).out ≤ z ↔ r ≤ z ∧ (u < T → u ≤ z) := by
  rw [consider_out]
  split <;> simp_all

private theorem pred_le_iff (z : ℚ) :
    (D.predM T).out ≤ z ↔ D.l ≤ z ∧ ∀ e ∈ D.es, ∀ w, w = D.lo e ∨ w = D.hi e →
      let u := (eventM (D.k (D.i e)) (D.k (D.j e)) w).out
      u < T → u ≤ z := by
  suffices h : ∀ es, (D.predScan T es).out ≤ z ↔ D.l ≤ z ∧ ∀ e ∈ es, ∀ w,
      w = D.lo e ∨ w = D.hi e →
        let u := (eventM (D.k (D.i e)) (D.k (D.j e)) w).out
        u < T → u ≤ z from h D.es
  intro es
  induction es with
  | nil => simp [predScan,unitOp]
  | cons e es ih =>
    simp only [predScan,Meter.next,consider_le_iff,ih,List.forall_mem_cons]
    constructor
    · rintro ⟨⟨⟨base,tail⟩,lo⟩,hi⟩
      refine ⟨base,?_,tail⟩
      rintro w (rfl|rfl)
      · exact lo
      exact hi
    rintro ⟨base,head,tail⟩
    exact ⟨⟨⟨base,tail⟩,head _ (Or.inl rfl)⟩,head _ (Or.inr rfl)⟩

theorem le_predM : (D.l:ℝ) ≤ (D.predM T).out :=
  Rat.cast_le.mpr (((D.pred_le_iff T _).mp le_rfl).1)

theorem predM_ge {T : ℚ} {H s : ℝ} (le : (T:ℝ) ≤ H) (lt : s < T)
    (c : Candidate D.l H (fun e : {e // e ∈ D.es} => D.k (D.i e.val))
      (fun e => D.k (D.j e.val)) (fun e => D.lo e.val) (fun e => D.hi e.val) s) :
    s ≤ (D.predM T).out := by
  rcases c with rfl | rfl | ⟨⟨e,he⟩,w,side,_,eq⟩
  · exact D.le_predM T
  · exact False.elim (lt.not_ge le)
  have step (u : ℚ) (hu : u = D.lo e ∨ u = D.hi e)
      (eq : s = event (D.k (D.i e)) (D.k (D.j e)) u) : s ≤ (D.predM T).out := by
    rw [← eventM_real] at eq
    rw [eq] at lt ⊢
    exact Rat.cast_le.mpr (((D.pred_le_iff T _).mp le_rfl).2 e he u hu (Rat.cast_lt.mp lt))
  rcases side with rfl|rfl
  · exact step _ (Or.inl rfl) eq
  exact step _ (Or.inr rfl) eq

assert_kernel_only predM_steps
assert_kernel_only le_predM
assert_kernel_only predM_lt
assert_kernel_only predM_ge

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
