import TetraStereo.Combinatorics.UniversalPivot
import TetraStereo.Combinatorics.UniversalMeterTally

/-!
# Work of equality aggregation and exact query multiplicity

The arithmetic RAM charges construction of the sum of squares, the
residual list, the zero test, the fallback and the distinct-root tally.
A unit surcharge counts invocations inside the new tally separately
from any calls made by the old residual witness fallback. When a
symbolic guard needs both continuations, each is constructed once.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
variable {α : Type}

def squaresM : Conditions α → Meter (UP α)
  | [] => unitOp []
  | (p,k)::ps =>
    if k = 0 then
      ((timesM p p).both (squaresM ps) Prod.mk).next fun z => plusM z.1 z.2
    else (squaresM ps).localOp id

def strictRowsM : Conditions α → Meter (Conditions α)
  | [] => unitOp []
  | (p,k)::ps => (strictRowsM ps).localOp fun rs => if k = 0 then rs else (p,k)::rs

@[simp] theorem squaresM_out (ps : Conditions α) : (squaresM ps).out = squares ps := by
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    rw [squaresM,squares]
    split <;> simp only [Meter.both,Meter.next,Meter.localOp,id,timesM_out,plusM_out,ih]

@[simp] theorem strictRowsM_out (ps : Conditions α) : (strictRowsM ps).out = strictRows ps := by
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    rw [strictRowsM,strictRows]
    simp only [Meter.localOp,ih]

theorem strictRowsM_steps (ps : Conditions α) :
    (strictRowsM ps).steps = ps.length + 1 := by
  induction ps with
  | nil => rfl
  | cons t ps ih => cases t; exact congrArg Nat.succ ih

/-- If the input coefficient lists have length at most n, the aggregated
list has length at most 2n, independent of the number of equalities. -/
theorem squares_length (ps : Conditions α) (n : ℕ) (h : ∀ t ∈ ps, t.1.length ≤ n) :
    (squares ps).length ≤ 2*n := by
  induction ps with
  | nil => simp [squares]
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    have hp : p.length ≤ n := h (p,k) (by simp)
    have hs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [squares]
    split
    · rw [UP.plus_length]
      have := times_length p p
      omega
    exact hs

theorem squaresM_bound (ps : Conditions α) (n : ℕ) (h : ∀ t ∈ ps, t.1.length ≤ n) :
    (squaresM ps).steps ≤ 1 + ps.length * (2*n*n + 6*n + 4) := by
  induction ps with
  | nil => simp [squaresM,unitOp]
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    have hp : p.length ≤ n := h (p,k) (by simp)
    have hs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [squaresM,List.length_cons,Nat.succ_mul]
    split
    · simp only [Meter.next,Meter.both,timesM_out,squaresM_out]
      have hm : (timesM p p).steps ≤ 1+n*(2*n+4) := (timesM_bound p p).trans (by gcongr)
      have ha := plusM_bound (UP.times p p) (squares ps)
      have hl := times_length p p
      nlinarith only [hs,hm,ha,hl,hp]
    simp only [Meter.localOp]
    omega

def residualWitnessM (ps : Conditions α) : Meter (Formula α) :=
  if ps.isEmpty then unitOp .top else (witnessM ps).localOp id

@[simp] theorem residualWitnessM_out (ps : Conditions α) :
    (residualWitnessM ps).out = residualWitness ps := by
  cases ps <;> simp [residualWitnessM,residualWitness,unitOp,Meter.localOp]

def pivotGuardM (u : Branch α ℤ) (yes no : Unit → Meter (Formula α)) : Meter (Formula α) :=
  match u with
  | .leaf s => if s = 0 then (yes ()).localOp id else (no ()).localOp id
  | .fork .. =>
    let z := chooseM (fun s => unitOp (if s = 0 then .top else .bot)) u
    z.both ((yes ()).both (no ()) Prod.mk) (fun g a =>
      .or (.and g a.1) (.and (.not g) a.2))

@[simp] theorem pivotGuardM_out (u : Branch α ℤ) (yes no : Unit → Meter (Formula α)) :
    (pivotGuardM u yes no).out = pivotGuard u (fun x => (yes x).out) (fun x => (no x).out) := by
  cases u with
  | leaf s =>
    by_cases hs : s = 0 <;> simp [pivotGuardM,pivotGuard,hs,Meter.localOp]
  | fork g l r => simp [pivotGuardM,pivotGuard,Meter.both,unitOp]

def rootWithM (q : QMeter α) (rs : Conditions α) :=
  (tallyM q [1] rs).next fun t =>
    chooseM (fun k => unitOp (if 0 < k then .top else .bot)) t

def pivotWithM (q : UP α → QMeter α) (ps : Conditions α) :=
  (squaresM ps).next fun f => (strictRowsM ps).next fun rs =>
    (endM f true).next fun u => pivotGuardM u
      (fun _ => residualWitnessM rs) (fun _ => rootWithM (q f) rs)

def pivotM (ps : Conditions α) := pivotWithM queryM ps

@[simp] theorem pivotM_out (ps : Conditions α) : (pivotM ps).out = pivot ps := by
  have he (f : UP α) (rs : Conditions α) : (rootWithM (queryM f) rs).out =
      rootMatch (rootQuery f) rs := rootM_out f rs
  simp [pivotM,pivotWithM,Meter.next,he,pivot]

def hasTally : Branch α ℤ → Bool
  | .leaf s => decide (s ≠ 0)
  | .fork .. => true

private theorem rootWithM_calls (q : QMeter α) (rs : Conditions α)
    (valid : ∀ t ∈ rs, t.2 = 0 ∨ t.2 = 1 ∨ t.2 = -1) :
    (rootWithM (surcharge q) rs).steps = (rootWithM q rs).steps + 2^rs.length := by
  simp only [rootWithM,Meter.next,surcharge_out,exact_calls q _ _ valid]
  omega

private theorem pivotGuardM_calls (u : Branch α ℤ) (q : QMeter α) (rs : Conditions α)
    (valid : ∀ t ∈ rs, t.2 = 0 ∨ t.2 = 1 ∨ t.2 = -1) :
    let run := fun k => (pivotGuardM u (fun _ => residualWitnessM rs)
      (fun _ => rootWithM k rs)).steps
    run (surcharge q) = run q + if hasTally u then 2^rs.length else 0 := by
  cases u with
  | leaf s =>
    by_cases hs : s = 0
    · simp [pivotGuardM,hasTally,hs]
    simp [pivotGuardM,hasTally,hs,Meter.localOp,rootWithM_calls q _ valid]
    omega
  | fork g l r =>
    simp only [pivotGuardM,hasTally,if_true,Meter.both,rootWithM_calls q _ valid]
    omega

/-- Exact number of calls to the equality pivot's root oracle. This
counts emitted work, including the nonzero side of a symbolic test.
The residual-only fallback is charged identically on both sides. -/
theorem pivot_exact_calls (q : UP α → QMeter α) (ps : Conditions α)
    (valid : ∀ t ∈ ps, t.2 = 0 ∨ t.2 = 1 ∨ t.2 = -1) :
    (pivotWithM (fun f => surcharge (q f)) ps).steps =
      (pivotWithM q ps).steps +
        if hasTally (UP.endSign (squares ps) true) then 2^(strictRows ps).length else 0 := by
  have v : ∀ t ∈ strictRows ps, t.2 = 0 ∨ t.2 = 1 ∨ t.2 = -1 :=
    fun t ht => valid _ ((strictRows_mem t ps).mp ht).1
  simp only [pivotWithM,Meter.next,squaresM_out,strictRowsM_out,endM_out]
  have h := pivotGuardM_calls (UP.endSign (squares ps) true) (q (squares ps)) _ v
  dsimp only at h
  omega

theorem one_pivot_call (ps : Conditions α) (h : ∀ t ∈ ps, t.2 = 0)
    (ht : hasTally (UP.endSign (squares ps) true) = true) :
    (pivotWithM (fun f => surcharge (queryM f)) ps).steps = (pivotM ps).steps + 1 := by
  rw [pivot_exact_calls queryM ps (fun t ht => Or.inl (h t ht)),if_pos ht,strictRows_nil ps h]
  simp [pivotM]

/-- One semantic witness of a nonvanishing equation suffices. The
result does not require deciding symbolic polynomial identity. -/
theorem one_nontrivial_call (ps : Conditions α) (h : ∀ t ∈ ps, t.2 = 0)
    (ρ : α → ℝ) (x : ℝ) (p : UP α) (hp : (p,0) ∈ ps)
    (hne : (UP.spec ρ p).eval x ≠ 0) :
    (pivotWithM (fun f => surcharge (queryM f)) ps).steps = (pivotM ps).steps + 1 := by
  have hs : UP.spec ρ (squares ps) ≠ 0 := by
    intro hz
    have hm : matchAt ρ ps x := (squares_iff ρ ps x).mpr
      ⟨by simp [hz],by simp [strictRows_nil ps h,matchAt]⟩
    exact hne ((sign_eq_zero _).mp (hm (p,0) hp))
  apply one_pivot_call ps h
  have he : (UP.endSign (squares ps) true).read ρ ≠ 0 := by
    simp [infinitySign,sign_eq_zero,hs]
  cases e : UP.endSign (squares ps) true with
  | leaf s =>
    rw [e,Branch.read_leaf] at he
    exact decide_eq_true he
  | fork _ _ _ => rfl

assert_kernel_only one_nontrivial_call
assert_kernel_only squares_length
assert_kernel_only squaresM_bound
assert_kernel_only pivotM_out
assert_kernel_only pivot_exact_calls
assert_kernel_only one_pivot_call

end TetraStereo.Combinatorics.Universal.Work
