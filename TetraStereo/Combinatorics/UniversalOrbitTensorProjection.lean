import TetraStereo.Combinatorics.UniversalOrbitRecords
import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax

/-!
# A comparison of entire sets of compatible continuations

The left input can itself be a tuple of coordinates or choices.
Equivalence of two left inputs is an assertion about *all* right
inputs. This permits infinitely many and arbitrarily close inputs.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Energy.Scale
variable {α β B : Type}

def future (R : Formula (α ⊕ β)) (x : α → ℝ) :=
  {y : β → ℝ | R.Holds (Sum.elim x y)}

def sides (R : Formula (α ⊕ β)) (j : α → α ⊕ α) : Formula (β ⊕ (α ⊕ α)) :=
  R.rename (Sum.elim (Sum.inr ∘ j) Sum.inl)

def mismatch (R : Formula (α ⊕ β)) :=
  let A := sides R Sum.inl
  let B := sides R Sum.inr
  (A.and B.not).or (B.and A.not)

def equivalent [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β)
    (R : Formula (α ⊕ β)) : Formula (α ⊕ α) :=
  match xs with
  | [] => .top
  | i :: _ => (someF ys (.inl i) (mismatch R)).not

theorem sides_iff (R : Formula (α ⊕ β)) (j : α → α ⊕ α) (x : α ⊕ α → ℝ) (y : β → ℝ) :
    (sides R j).Holds (Sum.elim y x) ↔ y ∈ future R (x ∘ j) := by
  rw [sides,Formula.holds_rename]
  have e : Sum.elim y x ∘ Sum.elim (Sum.inr ∘ j) Sum.inl = Sum.elim (x ∘ j) y := by
    funext i; cases i <;> rfl
  rw [e]
  rfl

theorem mismatch_iff (R : Formula (α ⊕ β)) (x x' : α → ℝ) (y : β → ℝ) :
    (mismatch R).Holds (Sum.elim y (Sum.elim x x')) ↔
      ¬ (y ∈ future R x ↔ y ∈ future R x') := by
  simp only [mismatch,Formula.Holds,sides_iff]
  change (_ ∈ future R x ∧ _ ∉ future R x' ∨ _ ∈ future R x' ∧ _ ∉ future R x) ↔ _
  tauto

variable [DecidableEq α] [DecidableEq β] {xs : List α} {ys : List β}

theorem equivalent_iff (full : ∀ i, i ∈ xs) (allRight : ∀ i, i ∈ ys)
    (R : Formula (α ⊕ β)) (x x' : α → ℝ) :
    (equivalent xs ys R).Holds (Sum.elim x x') ↔ future R x = future R x' := by
  cases xs with
  | nil =>
    have e : x = x' := by funext i; exact (List.not_mem_nil (full i)).elim
    subst x'
    exact iff_of_true trivial rfl
  | cons i is =>
    rw [equivalent,Formula.Holds,someF_iff _ allRight,Set.ext_iff]
    simp only [mismatch_iff,not_exists,not_not]

/-- Project one coordinate of the current class. The projection variable
and both left assignments use disjoint name spaces. -/
def fibreBody (i : α) (E : Formula (α ⊕ α)) (f : Formula α) : Formula (α ⊕ (Unit ⊕ α)) :=
  ((f.rename Sum.inl).and (E.rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))).and
    (.eq (.var (.inl i)) (.var (.inr (.inl ()))))

def fibre (xs : List α) (i : α) (E : Formula (α ⊕ α)) (f : Formula α) :=
  someF xs (Sum.inl ()) (fibreBody i E f)

def optionsAt (code : (α → ℝ) → B) (i : α) (f : Formula α) (b : B) :=
  {t | ∃ y, f.Holds y ∧ code y = b ∧ y i = t}

def Compares (E : Formula (α ⊕ α)) (code : (α → ℝ) → B) :=
  ∀ x y, E.Holds (Sum.elim x y) ↔ code x = code y

theorem fibre_iff (full : ∀ i, i ∈ xs) (i : α) {E : Formula (α ⊕ α)}
    {code : (α → ℝ) → B} (h : Compares E code) (f : Formula α) (x : α → ℝ) (t : ℝ) :
    (fibre xs i E f).Holds (Sum.elim (fun _ => t) x) ↔
      t ∈ optionsAt code i f (code x) := by
  rw [fibre,someF_iff _ full,optionsAt,mem_setOf]
  apply exists_congr
  intro y
  have e : Sum.elim y (Sum.elim (fun _ : Unit => t) x) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) =
      Sum.elim y x := by funext k; cases k <;> rfl
  simp only [fibreBody,Formula.Holds,Formula.holds_rename,e,h y x,Expr.eval,and_assoc]
  rfl

assert_kernel_only sides_iff
assert_kernel_only mismatch_iff
assert_kernel_only equivalent_iff
assert_kernel_only fibre_iff
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
