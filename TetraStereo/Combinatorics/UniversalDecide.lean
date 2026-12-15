import TetraStereo.Combinatorics.UniversalPivot
import TetraStereo.Combinatorics.UniversalRows

/-!
# Decision over all real assignments by elimination

The algorithm manipulates finite syntax, rational literals and integers.
There is no bound on the real coordinates, no sampling grid and no
assumption that a satisfying instance has a rational realization.
-/
namespace TetraStereo.Combinatorics.Universal

variable {α : Type}

def Expr.evalQ (ρ : α → ℚ) : Expr α → ℚ
  | var i => ρ i
  | rat q => q
  | add a b => a.evalQ ρ + b.evalQ ρ
  | sub a b => a.evalQ ρ - b.evalQ ρ
  | mul a b => a.evalQ ρ * b.evalQ ρ

def Formula.check (ρ : α → ℚ) : Formula α → Bool
  | top => true
  | bot => false
  | lt a b => decide (a.evalQ ρ < b.evalQ ρ)
  | le a b => decide (a.evalQ ρ ≤ b.evalQ ρ)
  | eq a b => decide (a.evalQ ρ = b.evalQ ρ)
  | and a b => a.check ρ && b.check ρ
  | or a b => a.check ρ || b.check ρ
  | not a => !(a.check ρ)

@[simp] theorem Expr.evalQ_cast (ρ : α → ℚ) (e : Expr α) :
    (e.evalQ ρ : ℝ) = e.eval (fun i => ↑(ρ i)) := by
  induction e <;> simp_all [evalQ]

theorem Formula.check_iff (ρ : α → ℚ) (f : Formula α) :
    f.check ρ = true ↔ f.Holds (fun i => ↑(ρ i)) := by
  induction f with
  | top | bot => simp [check]
  | lt | le | eq =>
    simp only [check,decide_eq_true_eq,Holds,← Expr.evalQ_cast]
    norm_cast
  | and _ _ h k | or _ _ h k => simp [check,h,k]
  | not a h => simp [check,← h]

variable [DecidableEq α]

def eliminate (i : α) (f : Formula α) : Formula α :=
  Formula.any (rows i f true) pivot

theorem eliminate_iff (ρ : α → ℝ) (i : α) (f : Formula α) :
    (eliminate i f).Holds ρ ↔ ∃ x, f.Holds (Function.update ρ i x) := by
  have h (x : ℝ) := rows_iff i ρ x f true
  simp only [if_true] at h
  simp only [eliminate,Formula.holds_any,pivot_iff,← h,accepts]
  exact ⟨fun ⟨p,hp,x,hx⟩ => ⟨x,p,hp,hx⟩,fun ⟨x,p,hp,hx⟩ => ⟨p,hp,x,hx⟩⟩

/-- Project away a list of variables. Repetitions are harmless. -/
def project : List α → Formula α → Formula α
  | [], f => f
  | i::xs, f => eliminate i (project xs f)

theorem project_iff (ρ : α → ℝ) (xs : List α) (f : Formula α) :
    (project xs f).Holds ρ ↔
      ∃ σ, (∀ j, j ∉ xs → σ j = ρ j) ∧ f.Holds σ := by
  induction xs generalizing ρ with
  | nil =>
    simp only [project,List.not_mem_nil,not_false_eq_true,true_implies]
    exact ⟨fun h => ⟨ρ,fun _ => rfl,h⟩,fun ⟨σ,h,k⟩ => funext h ▸ k⟩
  | cons i xs ih =>
    simp only [project,eliminate_iff,ih,List.mem_cons,not_or]
    constructor
    · rintro ⟨x,σ,h,k⟩
      exact ⟨σ,fun j hj => (h j hj.2).trans (Function.update_of_ne hj.1 _ _),k⟩
    rintro ⟨σ,h,k⟩
    refine ⟨σ i,σ,?_,k⟩
    intro j hj
    by_cases e : j = i
    · subst j; rw [Function.update_self]
    rw [Function.update_of_ne e]
    exact h j ⟨e,hj⟩

def decideSat (xs : List α) (f : Formula α) : Bool :=
  (project xs f).check (fun _ => 0)

theorem decideSat_iff (xs : List α) (f : Formula α) (full : ∀ i, i ∈ xs) :
    decideSat xs f = true ↔ f.Sat := by
  simp [decideSat,Formula.check_iff,project_iff,full,Formula.Sat]

theorem reject_iff (xs : List α) (f : Formula α) (full : ∀ i, i ∈ xs) :
    decideSat xs f = false ↔ ∀ ρ, ¬ f.Holds ρ := by
  rw [← Bool.not_eq_true,decideSat_iff xs f full]
  simp only [Formula.Sat,not_exists]

assert_kernel_only Formula.check_iff
assert_kernel_only eliminate_iff
assert_kernel_only project_iff
assert_kernel_only decideSat_iff
assert_kernel_only reject_iff
end TetraStereo.Combinatorics.Universal
