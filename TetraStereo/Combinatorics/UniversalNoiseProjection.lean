import TetraStereo.Combinatorics.UniversalNoiseBudget

/-!
# Which readings can be explained by one admissible realization?

A report carries a real vector of readings and a nonnegative scale.
Each channel has a rational width per scale and a polynomial prediction.
Two hypotheses can use different formulas on the same latent space.
-/
namespace TetraStereo.Combinatorics.Universal.Noise
open HexagonCage.Runtime Work Cell Energy.Scale Set
variable {α ι σ : Type}


structure Sensor (α ι : Type) where
  expr : ι → Expr α
  width : ι → ℚ

variable (P : Sensor α ι)

noncomputable def signal (x : α → ℝ) (i : ι) := (P.expr i).eval x
noncomputable def tol (r : ℝ) (i : ι) : ℝ := r * |(P.width i : ℝ)|

theorem nonnegative {r : ℝ} (hr : 0 ≤ r) (i : ι) : 0 ≤ tol P r i :=
  mul_nonneg hr (abs_nonneg _)

def image (A : Formula α) := {a | ∃ x, A.Holds x ∧ signal P x = a}

abbrev Report (ι : Type) := ι ⊕ Unit

def matchF (i : ι) : Formula (α ⊕ Report ι) :=
  Choice.Rate.within ((P.expr i).rename Sum.inl - Expr.var (.inr (.inl i)))
    (.var (.inr (.inr ())) * Expr.rat |P.width i|)

def fitF (is : List ι) (t : ℕ) (A : Formula α) : Formula (α ⊕ Report ι) :=
  (A.rename Sum.inl).and (budget (matchF P) is t)

def accept [DecidableEq α] [DecidableEq ι] (xs : List α) (is : List ι) (t : ℕ) (A : Formula α) :=
  someF xs (Sum.inr ()) (fitF P is t A)

def Explains [Fintype ι] (t : ℕ) (A : Formula α) (r : ℝ) (z : ι → ℝ) :=
  ∃ a ∈ image P A, Fits t (tol P r) a z

variable (t : ℕ) (A : Formula α) (r : ℝ) (z : ι → ℝ)
def report (z : ι → ℝ) (r : ℝ) := Sum.elim z (fun _ : Unit => r)

theorem matchF_iff (i : ι) (x : α → ℝ) :
    (matchF P i).Holds (Sum.elim x (report z r)) ↔
      ¬ tol P r i < |signal P x i - z i| := by
  simp [matchF,Choice.Rate.within_iff,Expr.eval_rename,report,signal,tol]

variable [Fintype ι] {is : List ι} (all : ∀ i, i ∈ is) (nd : is.Nodup)
include all nd

theorem fitF_iff (x : α → ℝ) :
    (fitF P is t A).Holds (Sum.elim x (report z r)) ↔
      A.Holds x ∧ Fits t (tol P r) (signal P x) z := by
  rw [fitF,Formula.Holds,Formula.holds_rename,
    budget_iff _ _ _ (fun i => matchF_iff P r z i x) all nd]
  rfl

variable [DecidableEq α] [DecidableEq ι] {xs : List α} (full : ∀ i, i ∈ xs)
include full

theorem accept_iff :
    (accept P xs is t A).Holds (report z r) ↔ Explains P t A r z := by
  rw [accept,someF_iff _ full]
  simp only [fitF_iff P t A r z all nd]
  constructor
  · rintro ⟨x,h,m⟩
    exact ⟨_,⟨x,h,rfl⟩,m⟩
  rintro ⟨_,⟨x,h,rfl⟩,m⟩
  exact ⟨x,h,m⟩

assert_kernel_only nonnegative
assert_kernel_only matchF_iff
assert_kernel_only fitF_iff
assert_kernel_only accept_iff
end TetraStereo.Combinatorics.Universal.Noise
