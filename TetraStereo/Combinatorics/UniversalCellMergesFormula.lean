import TetraStereo.Combinatorics.UniversalCellMotion

/-!
# Eliminate both endpoints of a strict barrier

A trial level, two placements, and a proposed merge height occupy
separate variable blocks. The last variable is the only free one in
the output. Each path test freezes both endpoints and the trial level.
-/
namespace TetraStereo.Combinatorics.Universal.Cell.Merges
open Energy Energy.ComponentCount Energy.Scale

variable {α : Type} [DecidableEq α] (xs : List α) (f : Formula (α ⊕ Unit))

abbrev Pair (α : Type) := α ⊕ (α ⊕ Unit)
abbrev Name (α : Type) := Unit ⊕ Pair α

def fixed : Pair α := .inr (.inr ())
def height : Name α := .inr fixed
def trial : Name α := .inl ()
def left (i : α) : Name α := .inr (.inl i)
def right (i : α) : Name α := .inr (.inr (.inl i))

def level (a : ℝ) := fibre f (fun _ => a)

def pathF : Formula (Name α) :=
  motion xs (f.rename (Sum.elim Sum.inl (fun _ => .inr trial)))
    (Expr.var ∘ left) (Expr.var ∘ right) trial

def earlyF : Formula (Name α) :=
  .and (.lt (.var trial) (.var height))
    (.and (f.rename (Sum.elim left (fun _ => trial))) (f.rename (Sum.elim right (fun _ => trial))))

def atF : Formula (Name α) :=
  let P := pathF xs f
  .and (P.imp (.le (.var height) (.var trial))) ((Formula.lt (.var height) (.var trial)).imp P)

def bothF : Formula (Pair α) :=
  .and (someF [()] fixed (earlyF f)) (everyF [()] fixed (atF xs f))

def catalogue : Formula Unit :=
  someF xs () (someF xs (.inr ()) (bothF xs f))

def pair (x y : α → ℝ) (m : ℝ) : Pair α → ℝ :=
  Sum.elim x (Sum.elim y (fun _ => m))

variable (x y : α → ℝ) (m : ℝ) (s : Unit → ℝ)

omit [DecidableEq α] in
theorem earlyF_iff :
    (earlyF f).Holds (Sum.elim s (pair x y m)) ↔
      s () < m ∧ x ∈ level f (s ()) ∧ y ∈ level f (s ()) := by
  have he (u : α → Name α) (v : α → ℝ) (e : ∀ j, Sum.elim s (pair x y m) (u j) = v j) :
      Sum.elim s (pair x y m) ∘ Sum.elim u (fun _ : Unit => trial) =
        Sum.elim v (fun _ => s ()) := by
    funext i
    cases i with
    | inl j => exact e j
    | inr => rfl
  simp only [earlyF,Formula.Holds,Expr.eval,Formula.holds_rename,
    he left x (fun _ => rfl),he right y (fun _ => rfl)]
  rfl

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem pathF_iff : (pathF xs f).Holds (Sum.elim s (pair x y m)) ↔
    JoinedIn (level f (s ())) x y := by
  rw [pathF,motion_iff _ _ _ _ _ full]
  have e (z : α → ℝ) :
      Sum.elim z (Sum.elim s (pair x y m)) ∘
        Sum.elim Sum.inl (fun _ : Unit => Sum.inr trial) = Sum.elim z (fun _ => s ()) := by
    funext i
    cases i <;> rfl
  simp only [fibre,Formula.holds_rename,e]
  rfl

theorem atF_iff :
    (atF xs f).Holds (Sum.elim s (pair x y m)) ↔
      (JoinedIn (level f (s ())) x y → m ≤ s ()) ∧
        (m < s () → JoinedIn (level f (s ())) x y) := by
  simp only [atF,Formula.Holds,Formula.holds_imp,pathF_iff xs f x y m s full,Expr.eval]
  rfl

assert_kernel_only earlyF_iff
assert_kernel_only pathF_iff
assert_kernel_only atF_iff
end TetraStereo.Combinatorics.Universal.Cell.Merges
