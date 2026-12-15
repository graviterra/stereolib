import TetraStereo.Combinatorics.UniversalQuantified

/-!
# Decisions about energy and shape in a common realization

The domain includes physical restrictions and any graph of auxiliary
variables. A separate target selects the state under investigation.
Competitors range over the whole domain. In particular the request
being tested cannot be used to forbid its own loss.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Quantified

variable {α : Type}

structure System (α : Type) where
  domain : Formula α
  target : Formula α
  energy : Expr α
  features : List (Expr α)

/-- The threshold on the separating surface is a strict energy rise.
The radius throughout is in *squared* feature distance. -/
inductive Request where
  | globalMin
  | localMin
  | strictShapeMin
  | wall (rise : ℚ)
  deriving DecidableEq, Repr

def Request.test (q : Request) (d r a b : Expr α) (t : Formula α) : Formula α :=
  match q with
  | .globalMin => .le a b
  | .localMin => (.lt d r : Formula α).imp (.le a b)
  | .strictShapeMin => (.lt d r : Formula α).imp
      (.and (.le a b) ((.eq a b : Formula α).imp (.eq d 0)))
  | .wall rise => .and ((.lt d r : Formula α).imp t)
      ((.eq d r : Formula α).imp (.lt (a + .rat rise) b))

def Request.Compare (q : Request) (d r a b : ℝ) (t : Prop) : Prop :=
  match q with
  | .globalMin => a ≤ b
  | .localMin => d < r → a ≤ b
  | .strictShapeMin => d < r → a ≤ b ∧ (a = b → d = 0)
  | .wall rise => (d < r → t) ∧ (d = r → a + rise < b)

theorem test_iff (ρ : α → ℝ) (q : Request) (d r a b : Expr α) (t : Formula α) :
    (q.test d r a b t).Holds ρ ↔
      q.Compare (d.eval ρ) (r.eval ρ) (a.eval ρ) (b.eval ρ) (t.Holds ρ) := by
  cases q <;> simp [Request.test,Request.Compare]

noncomputable def delta (fs : List (Expr α)) (x y : α → ℝ) : ℝ :=
  (fs.map fun e => (e.eval x - e.eval y)^2).sum

theorem delta_cons (e : Expr α) (fs : List (Expr α)) (x y : α → ℝ) :
    delta (e::fs) x y = (e.eval x - e.eval y)^2 + delta fs x y := by simp [delta]

theorem delta_nonneg (fs : List (Expr α)) (x y : α → ℝ) : 0 ≤ delta fs x y := by
  induction fs with
  | nil => simp [delta]
  | cons a fs ih => rw [delta_cons]; exact add_nonneg (sq_nonneg _) ih

theorem delta_eq_zero (fs : List (Expr α)) (x y : α → ℝ) :
    delta fs x y = 0 ↔ fs.map (Expr.eval x) = fs.map (Expr.eval y) := by
  induction fs with
  | nil => simp [delta]
  | cons a fs ih =>
    rw [delta_cons,add_eq_zero_iff_of_nonneg (sq_nonneg _) (delta_nonneg ..)]
    simp [ih,sub_eq_zero]

@[simp] theorem delta_self (fs : List (Expr α)) (x : α → ℝ) : delta fs x x = 0 :=
  (delta_eq_zero ..).mpr rfl

abbrev Var (α : Type) := α ⊕ (Unit ⊕ α)
def center (i : α) : Var α := .inr (.inr i)
def radius : Expr (Var α) := .var (.inr (.inl ()))

def distance : List (Expr α) → Expr (Var α)
  | [] => 0
  | e::es =>
    let t := e.rename center - e.rename Sum.inl
    t*t + distance es

theorem distance_eval (fs : List (Expr α)) (ρ : Var α → ℝ) :
    (distance fs).eval ρ = delta fs (ρ ∘ center) (ρ ∘ Sum.inl) := by
  induction fs with
  | nil => simp [delta,distance]
  | cons e es ih => simp [distance,delta_cons,Expr.eval_rename,ih,sq]

def Criterion {X : Type} (allowed wanted : X → Prop) (energy : X → ℝ)
    (distance : X → X → ℝ) (q : Request) : Prop :=
  ∃ x r, 0 < r ∧ allowed x ∧ wanted x ∧
    ∀ y, allowed y → q.Compare (distance x y) r (energy x) (energy y) (wanted y)

variable (s : System α) (q : Request)

def Found : Prop :=
  Criterion (fun x => s.domain.Holds x) (fun x => s.target.Holds x)
    (fun x => s.energy.eval x) (delta s.features) q

def compareF : Formula (Var α) :=
  .and (.lt 0 radius) (.and (s.domain.rename center) (.and (s.target.rename center)
    ((s.domain.rename Sum.inl).imp
      (q.test (distance s.features) radius (s.energy.rename center) (s.energy.rename Sum.inl)
        (s.target.rename Sum.inl)))))

theorem compareF_iff (y : α → ℝ) (z : Unit ⊕ α → ℝ) :
    (compareF s q).Holds (Sum.elim y z) ↔
      0 < z (.inl ()) ∧ s.domain.Holds (z ∘ Sum.inr) ∧ s.target.Holds (z ∘ Sum.inr) ∧
      (s.domain.Holds y → q.Compare (delta s.features (z ∘ Sum.inr) y) (z (.inl ()))
        (s.energy.eval (z ∘ Sum.inr)) (s.energy.eval y) (s.target.Holds y)) := by
  simp only [compareF,Formula.Holds,Formula.holds_imp,Formula.holds_rename,test_iff,
    distance_eval,Expr.eval_rename,radius,Rat.cast_zero,Nat.cast_zero,Expr.eval]
  rfl

def query (xs : List α) : Quantified (Var α) :=
  exList ((Sum.inl () :: xs.map Sum.inr).map Sum.inr)
    (allList (xs.map Sum.inl) (.atom (compareF s q)))

variable [DecidableEq α] (xs : List α)

theorem run_iff (full : ∀ i, i ∈ xs) :
    (query s q xs).run = true ↔ Found s q := by
  have hu : ∀ i : Unit ⊕ α, i ∈ (Sum.inl () :: xs.map Sum.inr) := by
    rintro (u|j) <;> simp [full]
  rw [query,Quantified.run_iff,exists_right _ hu]
  simp only [forall_left xs full,Holds,compareF_iff]
  constructor
  · rintro ⟨z,h⟩
    have h₀ := h (fun _ => 0)
    exact ⟨z ∘ Sum.inr,z (.inl ()),h₀.1,h₀.2.1,h₀.2.2.1,fun y => (h y).2.2.2⟩
  rintro ⟨x,r,hr,hd,ht,h⟩
  exact ⟨Sum.elim (fun _ => r) x,fun y => ⟨hr,hd,ht,h y⟩⟩

theorem metered (full : ∀ i, i ∈ xs) :
    ((query s q xs).runM.out = true ↔ Found s q) ∧
      (query s q xs).runM.steps = (query s q xs).runCost :=
  ⟨by rw [runM_out,run_iff _ _ _ full],(runM_spec _).2⟩

assert_kernel_only delta_eq_zero
assert_kernel_only run_iff
assert_kernel_only metered
end TetraStereo.Combinatorics.Universal.Energy
