import TetraStereo.Combinatorics.UniversalContactLimit
import TetraStereo.Combinatorics.UniversalContactData

/-!
# Combining the rightmost local contact parameters

Start at the upper endpoint and take the minimum over the listed
contacts. Each entry costs one traversal step, its local test, a
continuation, a comparison and a selection. The empty list returns H.
There is no assumption that the edge list is exhaustive or duplicate free.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open Set HexagonCage.Runtime

variable {J E : Type} (D : Data J E) (H : ℚ) (f : E → Meter ℚ)

private def reduceM : List E → Meter ℚ
  | [] => unitOp H
  | e :: es => (reduceM es).next fun r =>
    (f e).next fun x =>
      (unitOp (decide (x ≤ r))).localOp fun ok => if ok then x else r

def minimizeM : Meter ℚ := reduceM H f D.es

private theorem reduceM_cons (e : E) (es : List E) :
    (reduceM H f (e :: es)).out =
      min (f e).out (reduceM H f es).out := by
  simp [reduceM,Meter.next,unitOp,Meter.localOp,min_def]

theorem minimizeM_steps {t : ℕ} (ht : ∀ e, (f e).steps = t) :
    (D.minimizeM H f).steps = D.es.length * (t+4) + 1 := by
  suffices aux : ∀ es, (reduceM H f es).steps = es.length * (t+4) + 1 from aux D.es
  intro es
  induction es with
  | nil => simp [reduceM,unitOp]
  | cons e es ih =>
    simp only [reduceM,Meter.next,Meter.localOp,unitOp,ht,ih,List.length_cons]
    ring

private theorem le_reduceM_iff (es : List E) (s : ℝ) :
    s ≤ ((reduceM H f es).out : ℝ) ↔
      s ≤ (H:ℝ) ∧ ∀ e ∈ es, s ≤ ((f e).out : ℝ) := by
  induction es with
  | nil => simp [reduceM,unitOp]
  | cons e es ih =>
    rw [reduceM_cons,Rat.cast_min,le_min_iff,ih,List.forall_mem_cons]
    tauto

theorem le_minimizeM_iff (s : ℝ) :
    s ≤ ((D.minimizeM H f).out : ℝ) ↔
      s ≤ (H:ℝ) ∧ ∀ e ∈ D.es, s ≤ ((f e).out : ℝ) :=
  le_reduceM_iff H f D.es s

theorem le_minimizeM {s : ℝ} (hH : s ≤ (H:ℝ))
    (he : ∀ e ∈ D.es, s ≤ ((f e).out : ℝ)) :
    s ≤ ((D.minimizeM H f).out : ℝ) := (D.le_minimizeM_iff H f s).mpr ⟨hH,he⟩

theorem minimizeM_le (e : E) (he : e ∈ D.es) :
    (D.minimizeM H f).out ≤ (f e).out :=
  Rat.cast_le.mp (((D.le_minimizeM_iff H f _).mp le_rfl).2 e he)

theorem minimizeM_cap : (D.minimizeM H f).out ≤ H :=
  Rat.cast_le.mp (((D.le_minimizeM_iff H f _).mp le_rfl).1)

variable (test : E → ℚ → Meter Bool)

def localM (e : E) : Meter ℚ :=
  limitM D.l H (D.k (D.i e)) (D.k (D.j e)) (D.lo e) (D.hi e) (test e)

def minM : Meter ℚ := D.minimizeM H (D.localM H test)

theorem localM_steps (e : E) {t : ℕ} (ht : ∀ x, (test e x).steps = t) :
    (D.localM H test e).steps = 3*t+45 :=
  limitM_steps _ _ _ _ _ _ _ ht

theorem minM_steps {t : ℕ} (ht : ∀ e x, (test e x).steps = t) :
    (D.minM H test).steps = D.es.length * (3*t+49) + 1 :=
  D.minimizeM_steps H (D.localM H test) (fun e => D.localM_steps H test e (ht e))

theorem le_minM_iff (s : ℝ) :
    s ≤ ((D.minM H test).out : ℝ) ↔
      s ≤ (H:ℝ) ∧ ∀ e ∈ D.es, s ≤ ((D.localM H test e).out : ℝ) :=
  D.le_minimizeM_iff H (D.localM H test) s

theorem le_minM {s : ℝ} (hH : s ≤ (H:ℝ))
    (he : ∀ e ∈ D.es, s ≤ ((D.localM H test e).out : ℝ)) :
    s ≤ ((D.minM H test).out : ℝ) := (D.le_minM_iff H test s).mpr ⟨hH,he⟩

theorem minM_le (e : E) (he : e ∈ D.es) :
    (D.minM H test).out ≤ (D.localM H test e).out :=
  D.minimizeM_le H (D.localM H test) e he

theorem minM_mem (band : D.l ≤ H) : (D.minM H test).out ∈ Icc D.l H := by
  refine ⟨Rat.cast_le.mp (D.le_minM H test (Rat.cast_le.mpr band) ?_),
    D.minimizeM_cap H (D.localM H test)⟩
  intro e _
  exact Rat.cast_le.mpr (limitM_mem D.l H (D.k (D.i e)) (D.k (D.j e))
    (D.lo e) (D.hi e) (test e) band).1

assert_kernel_only minimizeM_steps
assert_kernel_only le_minimizeM_iff
assert_kernel_only le_minimizeM
assert_kernel_only minimizeM_le
assert_kernel_only minimizeM_cap
assert_kernel_only localM_steps
assert_kernel_only minM_steps
assert_kernel_only le_minM_iff
assert_kernel_only le_minM
assert_kernel_only minM_le
assert_kernel_only minM_mem

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
