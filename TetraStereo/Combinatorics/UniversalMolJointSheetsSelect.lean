import TetraStereo.Combinatorics.UniversalMolJointSheetsDecode

/-!
# Finding a separating probe and recovering every line from the formula

Search the explicit finite range of integer probes. A counterexample to
a probe is a pair (x,y) whose entire line lies in the graph yet whose
slope is decoded incorrectly. A finite union of lines contains no other
complete line. Consequently the test checks all sheets at once without
requiring any as inputs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal

variable {f : Graph} {S : Family} {p : ℝ × ℝ}

theorem Covers.contained (h : Covers f S) :
    (∀ b : ℝ, f.Holds ![b,reading b p]) ↔ p ∈ S := by
  refine ⟨?_,fun hp b => (h _ _).mpr ⟨p,hp,rfl⟩⟩
  intro all
  obtain ⟨b,miss⟩ := (S.finite_toSet.image
    (fun q => (q.1-p.1)/(p.2-q.2))).exists_notMem
  obtain ⟨q,hq,e⟩ := (h _ _).mp (all b)
  have same : p.2 = q.2 := by
    by_contra ne
    apply miss
    refine ⟨q,hq,(div_eq_iff (sub_ne_zero.mpr ne)).mpr ?_⟩
    unfold reading at e
    linarith only [e]
  rw [reading,reading,same] at e
  exact (show p = q from Prod.ext (add_right_cancel e) same).symm ▸ hq

/-- Names 0 and 1 encode the intercept and slope, and 2 the probe. -/
def onLine (f : Graph) : Formula (Fin 3) :=
  Join.substF ![.var 2,.var 0 + .var 2 * .var 1,0] (f.rename ![0,1])

theorem onLine_iff (f : Graph) (ρ : Fin 3 → ℝ) (b : ℝ) :
    (onLine f).Holds (Function.update ρ 2 b) ↔
      f.Holds ![b,reading b (ρ 0,ρ 1)] := by
  rw [onLine,Join.holds_substF,Formula.holds_rename]
  apply iff_of_eq
  apply congrArg (fun τ => f.Holds τ)
  funext i
  fin_cases i <;> simp [Function.update,reading]

def predicted (f : Graph) (k : ℕ) : Expr (Fin 3) :=
  Join.substE (fun _ => .var 0 + .rat k * .var 1) ((slope f k).rename fun _ => 0)

theorem predicted_eval (f : Graph) (k : ℕ) (ρ : Fin 3 → ℝ) :
    (predicted f k).eval ρ = (slope f k).eval (fun _ => reading k (ρ 0,ρ 1)) := by
  rw [predicted,Join.eval_substE,Expr.eval_rename]
  simp [Function.comp_def,reading]

def failure (f : Graph) (k : ℕ) : Formula (Fin 3) :=
  .and (.not (eliminate 2 (onLine f).not)) (.not (.eq (predicted f k) (.var 1)))

theorem failure_iff (h : Covers f S) (k : ℕ) (ρ : Fin 3 → ℝ) :
    (failure f k).Holds ρ ↔
      (ρ 0,ρ 1) ∈ S ∧ (slope f k).eval (fun _ => reading k (ρ 0,ρ 1)) ≠ ρ 1 := by
  simp only [failure,Formula.Holds,eliminate_iff,onLine_iff,not_exists,not_not,
    predicted_eval,Expr.eval,h.contained]

def accurate (f : Graph) (k : ℕ) : Bool :=
  !decideSat (List.finRange 3) (failure f k)

theorem accurate_iff (h : Covers f S) (k : ℕ) :
    accurate f k = true ↔
      ∀ p ∈ S, (slope f k).eval (fun _ => reading k p) = p.2 := by
  rw [accurate,Bool.not_eq_true',reject_iff _ _ List.mem_finRange]
  constructor
  · intro ok p hp
    by_contra ne
    exact ok ![p.1,p.2,0] ((failure_iff h k _).mpr ⟨hp,ne⟩)
  intro all ρ fail
  obtain ⟨mem,bad⟩ := (failure_iff h k ρ).mp fail
  exact bad (all _ mem)

def index (f : Graph) : ℕ := ((List.range (bound f+1)).find? (accurate f)).getD 0

theorem found (h : Covers f S) :
    (List.range (bound f+1)).find? (accurate f) = some (index f) := by
  unfold index
  cases e : (List.range (bound f+1)).find? (accurate f) with
  | none =>
    obtain ⟨k,hk,ok⟩ := simultaneous h
    exact False.elim (List.find?_eq_none.mp e k (List.mem_range.mpr (by omega))
      ((accurate_iff h k).mpr (fun _ hp => slope_spec h ok hp)))
  | some => rfl

theorem index_le (h : Covers f S) : index f ≤ bound f :=
  Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some (found h)))

theorem recovers (h : Covers f S) (hp : p ∈ S) :
    decoded f (index f) (reading (index f) p) = p := by
  have e := (accurate_iff h _).mp (List.find?_some (found h)) p hp
  rw [decoded,intercept,Expr.eval_sub,Expr.eval_mul,e]
  simp [reading]

/-- The two polynomials and one vertical slice recover the family as
a set, so each valid scalar gives exactly one original line. -/
theorem family_iff (h : Covers f S) (p : ℝ × ℝ) :
    p ∈ S ↔ ∃ t : ℝ, (atIndex f (index f)).Holds (fun _ => t) ∧
      decoded f (index f) t = p := by
  constructor
  · intro hp
    exact ⟨_,(atIndex_iff _ _ _).mpr ((h _ _).mpr ⟨_,hp,rfl⟩),recovers h hp⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨q,hq,rfl⟩ := (h _ _).mp ((atIndex_iff _ _ _).mp ht)
  rw [recovers h hq]
  exact hq

theorem regenerate (h : Covers f S) (b t : ℝ) :
    f.Holds ![b,t] ↔ ∃ a : ℝ, (atIndex f (index f)).Holds (fun _ => a) ∧
      t = reading b (decoded f (index f) a) := by
  rw [h]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (family_iff h _).mp hp
    exact ⟨a,ha,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,(family_iff h _).mpr ⟨a,ha,rfl⟩,rfl⟩

assert_kernel_only Covers.contained
assert_kernel_only onLine_iff
assert_kernel_only predicted_eval
assert_kernel_only failure_iff
assert_kernel_only accurate_iff
assert_kernel_only found
assert_kernel_only index_le
assert_kernel_only recovers
assert_kernel_only family_iff
assert_kernel_only regenerate

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
