import TetraStereo.Combinatorics.UniversalMeterDecide

/-!
# First-order real constraints and measurement-dependent realization

A quantifier changes the value of its name only in its own body.
Elimination proceeds inside out and preserves truth at every assignment,
even when the same name is rebound. Parameter and coordinate variables
in the two application builders use disjoint name spaces. Both requests
explicitly require the measurement domain to have at least one point.
-/

namespace TetraStereo.Combinatorics.Universal

variable {α β : Type}

def Expr.rename (r : α → β) : Expr α → Expr β
  | .var i => .var (r i)
  | .rat q => .rat q
  | .add a b => .add (rename r a) (rename r b)
  | .sub a b => .sub (rename r a) (rename r b)
  | .mul a b => .mul (rename r a) (rename r b)

def Formula.rename (r : α → β) : Formula α → Formula β
  | .top => .top
  | .bot => .bot
  | .lt a b => .lt (a.rename r) (b.rename r)
  | .le a b => .le (a.rename r) (b.rename r)
  | .eq a b => .eq (a.rename r) (b.rename r)
  | .and a b => .and (rename r a) (rename r b)
  | .or a b => .or (rename r a) (rename r b)
  | .not a => .not (rename r a)

theorem Expr.eval_rename (r : α → β) (ρ : β → ℝ) (a : Expr α) :
    (a.rename r).eval ρ = a.eval (ρ ∘ r) := by
  induction a <;> simp_all [rename]

theorem Formula.holds_rename (r : α → β) (ρ : β → ℝ) (f : Formula α) :
    (f.rename r).Holds ρ ↔ f.Holds (ρ ∘ r) := by
  induction f <;> simp_all [rename,Expr.eval_rename]

inductive Quantified (α : Type) where
  | atom (f : Formula α)
  | and (p q : Quantified α)
  | or (p q : Quantified α)
  | not (p : Quantified α)
  | ex (i : α) (p : Quantified α)
  | all (i : α) (p : Quantified α)
  deriving Repr, DecidableEq

namespace Quantified

def imp (p q : Quantified α) := p.not.or q

def exList (xs : List α) (p : Quantified α) := xs.foldr ex p
def allList (xs : List α) (p : Quantified α) := (exList xs p.not).not

section Core
variable [DecidableEq α]

def Holds (ρ : α → ℝ) : Quantified α → Prop
  | .atom f => f.Holds ρ
  | .and p q => Holds ρ p ∧ Holds ρ q
  | .or p q => Holds ρ p ∨ Holds ρ q
  | .not p => ¬ Holds ρ p
  | .ex i p => ∃ x : ℝ, Holds (Function.update ρ i x) p
  | .all i p => ∀ x : ℝ, Holds (Function.update ρ i x) p

def compile : Quantified α → Formula α
  | .atom f => f
  | .and p q => .and p.compile q.compile
  | .or p q => .or p.compile q.compile
  | .not p => .not p.compile
  | .ex i p => eliminate i p.compile
  | .all i p => .not (eliminate i (.not p.compile))

theorem compile_iff (ρ : α → ℝ) (p : Quantified α) :
    p.compile.Holds ρ ↔ p.Holds ρ := by
  induction p generalizing ρ <;> simp_all [compile,Holds,eliminate_iff]

theorem holds_imp (ρ : α → ℝ) (p q : Quantified α) :
    (p.imp q).Holds ρ ↔ (p.Holds ρ → q.Holds ρ) := by
  simp only [imp,Holds]
  tauto

theorem compile_exList (xs : List α) (p : Quantified α) :
    (exList xs p).compile = project xs p.compile := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [show exList (i::xs) p = .ex i (exList xs p) by rfl,compile,ih,project]

theorem holds_exList (ρ : α → ℝ) (xs : List α) (p : Quantified α) :
    (exList xs p).Holds ρ ↔ ∃ σ, (∀ j, j ∉ xs → σ j = ρ j) ∧ p.Holds σ := by
  rw [← compile_iff,compile_exList,project_iff]
  simp only [compile_iff]

theorem holds_allList (ρ : α → ℝ) (xs : List α) (p : Quantified α) :
    (allList xs p).Holds ρ ↔ ∀ σ, (∀ j, j ∉ xs → σ j = ρ j) → p.Holds σ := by
  simp [allList,Holds,holds_exList]

/-- For a closed statement the initial assignment is immaterial.
For free names this particular evaluator assigns zero. -/
def run (p : Quantified α) : Bool := p.compile.check (fun _ => 0)

theorem run_iff (p : Quantified α) : p.run = true ↔ p.Holds (fun _ => 0) := by
  simp [run,Formula.check_iff,compile_iff]

open HexagonCage.Runtime Work

def compileM : Quantified α → Meter (Formula α)
  | .atom f => unitOp f
  | .and p q => p.compileM.both q.compileM Formula.and
  | .or p q => p.compileM.both q.compileM Formula.or
  | .not p => p.compileM.localOp Formula.not
  | .ex i p => p.compileM.next (eliminateM i)
  | .all i p => ((p.compileM.localOp Formula.not).next (eliminateM i)).localOp Formula.not

def cost : Quantified α → ℕ
  | .atom _ => 1
  | .and p q | .or p q => p.cost + q.cost + 1
  | .not p => p.cost + 1
  | .ex i p => p.cost + stageCost i p.compile + 1
  | .all i p => p.cost + 1 + stageCost i p.compile.not + 1 + 1

@[simp] theorem compileM_out (p : Quantified α) : p.compileM.out = p.compile := by
  induction p <;> simp_all only [compileM,unitOp,Meter.both,Meter.localOp,Meter.next,
    eliminateM_out,compile]

theorem compileM_steps (p : Quantified α) : p.compileM.steps = p.cost := by
  induction p <;> simp_all only [compileM,cost,unitOp,Meter.both,Meter.localOp,Meter.next,
    eliminateM_steps,compileM_out]

def runM (p : Quantified α) := p.compileM.next (checkM (fun _ => 0))

def runCost (p : Quantified α) := p.cost + formulaNodes p.compile + 1

theorem runM_out (p : Quantified α) : p.runM.out = p.run := by
  simp [runM,run,Meter.next]

theorem runM_spec (p : Quantified α) :
    (p.runM.out = true ↔ p.Holds (fun _ => 0)) ∧ p.runM.steps = p.runCost := by
  refine ⟨by rw [runM_out,run_iff],?_⟩
  simp only [runM,runCost,Meter.next,compileM_steps,compileM_out,checkM_steps]

end Core

assert_kernel_only Formula.holds_rename
assert_kernel_only compile_iff
assert_kernel_only holds_exList
assert_kernel_only holds_allList
assert_kernel_only run_iff
assert_kernel_only runM_spec

/-! ## Two quantifier orders for uncertain measurements -/

section Applications

variable {μ ξ : Type}

def measured (domain : Formula μ) : Quantified (μ ⊕ ξ) :=
  .atom (domain.rename Sum.inl)

/-- Every admissible measurement permits its own common placement. -/
def robust (params : List μ) (coords : List ξ) (domain : Formula μ)
    (body : Formula (μ ⊕ ξ)) : Quantified (μ ⊕ ξ) :=
  .and (exList (params.map Sum.inl) (measured domain))
    (allList (params.map Sum.inl) ((measured domain).imp
      (exList (coords.map Sum.inr) (.atom body))))

/-- One and the same placement must work for every measurement. -/
def fixed (params : List μ) (coords : List ξ) (domain : Formula μ)
    (body : Formula (μ ⊕ ξ)) : Quantified (μ ⊕ ξ) :=
  .and (exList (params.map Sum.inl) (measured domain))
    (exList (coords.map Sum.inr) (allList (params.map Sum.inl)
      ((measured domain).imp (.atom body))))

variable [DecidableEq μ] [DecidableEq ξ]

theorem exists_left (xs : List μ) (full : ∀ i, i ∈ xs)
    (ρ : (μ ⊕ ξ) → ℝ) (p : Quantified (μ ⊕ ξ)) :
    (exList (xs.map Sum.inl) p).Holds ρ ↔
      ∃ u : μ → ℝ, p.Holds (Sum.elim u (ρ ∘ Sum.inr)) := by
  rw [holds_exList]
  constructor
  · rintro ⟨σ,h,hp⟩
    have e : Sum.elim (σ ∘ Sum.inl) (ρ ∘ Sum.inr) = σ := by
      funext i
      cases i with
      | inl => rfl
      | inr j => exact (h (.inr j) (by simp)).symm
    exact ⟨σ ∘ Sum.inl,by rw [e]; exact hp⟩
  · rintro ⟨u,hu⟩
    refine ⟨_,?_,hu⟩
    rintro (i|j) hi
    · exact (hi (List.mem_map.mpr ⟨i,full i,rfl⟩)).elim
    · rfl

theorem exists_right (xs : List ξ) (full : ∀ i, i ∈ xs)
    (ρ : (μ ⊕ ξ) → ℝ) (p : Quantified (μ ⊕ ξ)) :
    (exList (xs.map Sum.inr) p).Holds ρ ↔
      ∃ x : ξ → ℝ, p.Holds (Sum.elim (ρ ∘ Sum.inl) x) := by
  rw [holds_exList]
  constructor
  · rintro ⟨σ,h,hp⟩
    have e : Sum.elim (ρ ∘ Sum.inl) (σ ∘ Sum.inr) = σ := by
      funext i
      cases i with
      | inl j => exact (h (.inl j) (by simp)).symm
      | inr => rfl
    exact ⟨σ ∘ Sum.inr,by rw [e]; exact hp⟩
  · rintro ⟨x,hx⟩
    refine ⟨_,?_,hx⟩
    rintro (i|j) hi
    · rfl
    · exact (hi (List.mem_map.mpr ⟨j,full j,rfl⟩)).elim

theorem forall_left (xs : List μ) (full : ∀ i, i ∈ xs)
    (ρ : (μ ⊕ ξ) → ℝ) (p : Quantified (μ ⊕ ξ)) :
    (allList (xs.map Sum.inl) p).Holds ρ ↔
      ∀ u : μ → ℝ, p.Holds (Sum.elim u (ρ ∘ Sum.inr)) := by
  simp only [allList,Holds,exists_left xs full,not_exists,not_not]

theorem measured_iff (domain : Formula μ) (u : μ → ℝ) (x : ξ → ℝ) :
    (measured domain).Holds (Sum.elim u x) ↔ domain.Holds u := by
  rw [measured,Holds,Formula.holds_rename]
  rfl

variable (params : List μ) (coords : List ξ) (domain : Formula μ)
  (body : Formula (μ ⊕ ξ)) (hp : ∀ i, i ∈ params) (hc : ∀ i, i ∈ coords)

include hp hc

theorem robust_iff (ρ : (μ ⊕ ξ) → ℝ) :
    (robust params coords domain body).Holds ρ ↔
      domain.Sat ∧ ∀ u : μ → ℝ, domain.Holds u → ∃ x : ξ → ℝ, body.Holds (Sum.elim u x) := by
  simp only [robust,Holds,exists_left params hp,forall_left params hp,holds_imp,
    exists_right coords hc,measured_iff]
  rfl

theorem fixed_iff (ρ : (μ ⊕ ξ) → ℝ) :
    (fixed params coords domain body).Holds ρ ↔
      domain.Sat ∧ ∃ x : ξ → ℝ, ∀ u : μ → ℝ, domain.Holds u → body.Holds (Sum.elim u x) := by
  simp only [fixed,Holds,exists_left params hp,forall_left params hp,holds_imp,
    exists_right coords hc,measured_iff]
  rfl

theorem robust_run_iff :
    (robust params coords domain body).run = true ↔
      domain.Sat ∧ ∀ u : μ → ℝ, domain.Holds u → ∃ x : ξ → ℝ, body.Holds (Sum.elim u x) := by
  rw [run_iff,robust_iff params coords domain body hp hc]

theorem fixed_run_iff :
    (fixed params coords domain body).run = true ↔
      domain.Sat ∧ ∃ x : ξ → ℝ, ∀ u : μ → ℝ, domain.Holds u → body.Holds (Sum.elim u x) := by
  rw [run_iff,fixed_iff params coords domain body hp hc]

theorem empty_rejected (h : ¬domain.Sat) :
    (robust params coords domain body).run = false ∧
      (fixed params coords domain body).run = false := by
  rw [← Bool.not_eq_true,← Bool.not_eq_true,robust_run_iff params coords domain body hp hc,
    fixed_run_iff params coords domain body hp hc]
  simp [h]

theorem fixed_implies_robust (h : (fixed params coords domain body).run = true) :
    (robust params coords domain body).run = true := by
  obtain ⟨hd,x,hx⟩ := (fixed_run_iff params coords domain body hp hc).mp h
  exact (robust_run_iff params coords domain body hp hc).mpr
    ⟨hd,fun u hu => ⟨x,hx u hu⟩⟩

end Applications

assert_kernel_only robust_iff
assert_kernel_only fixed_iff
assert_kernel_only robust_run_iff
assert_kernel_only fixed_run_iff
assert_kernel_only empty_rejected
assert_kernel_only fixed_implies_robust

theorem run_exList_iff [DecidableEq α] (names : List α) (p : Quantified α)
    (full : ∀ i, i ∈ names) :
    (exList names p).run = true ↔ ∃ ρ, p.Holds ρ := by
  simp [run_iff,holds_exList,full]

theorem run_allList_iff [DecidableEq α] (names : List α) (p : Quantified α)
    (full : ∀ i, i ∈ names) :
    (allList names p).run = true ↔ ∀ ρ, p.Holds ρ := by
  simp [run_iff,holds_allList,full]

namespace Example

/-- A distance measurement t between 1 and 2 for one point on the
real line, relative to the fixed origin. The unknown coordinate x
must satisfy x² = t². -/
def interval : Formula Unit := .and (.le 1 (.var ())) (.le (.var ()) 2)

def fromOrigin : Formula (Unit ⊕ Unit) :=
  let t : Expr (Unit ⊕ Unit) := .var (.inl ())
  let x : Expr (Unit ⊕ Unit) := .var (.inr ())
  .eq (x*x) (t*t)

theorem quantifier_order :
    (robust [()] [()] interval fromOrigin).run = true ∧
    (fixed [()] [()] interval fromOrigin).run = false := by
  have full : ∀ i : Unit, i ∈ [()] := by simp
  rw [robust_run_iff _ _ _ _ full full,← Bool.not_eq_true,
    fixed_run_iff _ _ _ _ full full]
  have one : interval.Holds (fun _ => 1) := by norm_num [interval]
  have two : interval.Holds (fun _ => 2) := by norm_num [interval]
  constructor
  · refine ⟨⟨_,one⟩,fun u _ => ⟨u,?_⟩⟩
    rfl
  · rintro ⟨_,x,hx⟩
    have h₁ := hx _ one
    have h₂ := hx _ two
    change x () * x () = 1*1 at h₁
    change x () * x () = 2*2 at h₂
    linarith only [h₁,h₂]

/-- The inner existential binds the same name as the outer universal.
The last equality outside it still reads the outer value. -/
theorem shadowing :
    (all () (imp (.atom (.eq (.var ()) 0))
      (.and (.ex () (.atom (.eq (.var ()) 1))) (.atom (.eq (.var ()) 0))))).run = true := by
  rw [run_iff,Holds]
  intro x
  rw [holds_imp]
  intro h
  rw [Holds]
  refine ⟨?_,h⟩
  rw [Holds]
  exact ⟨1,by simp [Holds]⟩

end Example

assert_kernel_only run_exList_iff
assert_kernel_only run_allList_iff
assert_kernel_only Example.quantifier_order
assert_kernel_only Example.shadowing

end Quantified
end TetraStereo.Combinatorics.Universal
