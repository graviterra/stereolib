import TetraStereo.Combinatorics.UniversalChoiceProgram
import TetraStereo.Combinatorics.UniversalCellMotion

/-! # A path component as a quantifier-free formula with a coded base point

For a requested feature list the second query asks for a point in the
same path component at which at least one observable has changed.
All intermediate configurations must satisfy the original formula.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open Energy Energy.ComponentCount Energy.Scale

def domain (f : Formula α) := {x | f.Holds x}

theorem lift_domain (f : Formula α) (b : β → ℝ) :
    fibre (f.rename Sum.inl) b = domain f := by
  ext x
  exact Formula.holds_rename _ _ _

noncomputable def readings (es : List (Expr α)) (x : α → ℝ) := es.map (Expr.eval x)

def changes (es : List (Expr α)) : Formula (α ⊕ α) :=
  (Formula.all es fun e => .eq (e.rename Sum.inl) (e.rename Sum.inr)).not

theorem changes_iff (es : List (Expr α)) (x y : α → ℝ) :
    (changes es).Holds (Sum.elim x y) ↔ readings es x ≠ readings es y := by
  simp only [changes,Formula.Holds,Formula.holds_all,Expr.eval_rename,readings,
    ne_eq,List.map_inj_left]
  rfl

variable [DecidableEq α]

def reachable (xs : List α) (f : Formula α) (i : α) : Formula (α ⊕ α) :=
  motion xs (f.rename Sum.inl) (Expr.var ∘ Sum.inl) (Expr.var ∘ Sum.inr) (.inl i)

def fromRecord (xs : List α) (f : Formula α) (r : Record α)
    (condition : Formula (α ⊕ α)) : Formula α :=
  match xs with
  | [] => f.and (condition.rename (Sum.elim id id))
  | i :: _ => someF xs i (((bindings r).rename Sum.inl).and
      ((reachable xs f i).and condition))

def block (xs : List α) (f : Formula α) (r : Record α) :=
  fromRecord xs f r .top

def contrast (xs : List α) (f : Formula α) (r : Record α) (es : List (Expr α)) :=
  fromRecord xs f r (changes es)

variable [Fintype α] {xs : List α} {r : Record α} {f : Formula α} {x : α → ℝ}

theorem reachable_iff (full : ∀ j, j ∈ xs) (i : α) (f : Formula α) (x y : α → ℝ) :
    (reachable xs f i).Holds (Sum.elim x y) ↔ JoinedIn (domain f) x y := by
  rw [reachable,motion_iff _ _ _ _ _ full,lift_domain]
  rfl

theorem fromRecord_iff (full : ∀ i, i ∈ xs) (tags : r.map Prod.fst = xs)
    (hx : States r x) (hf : f.Holds x) (condition : Formula (α ⊕ α)) (y : α → ℝ) :
    (fromRecord xs f r condition).Holds y ↔
      JoinedIn (domain f) x y ∧ condition.Holds (Sum.elim x y) := by
  cases xs with
  | nil =>
    have e : y = x := by funext i; exact (List.not_mem_nil (full i)).elim
    subst y
    have eq : x ∘ Sum.elim id id = Sum.elim x x := by funext j; cases j <;> rfl
    rw [fromRecord,Formula.Holds,Formula.holds_rename,eq,and_iff_right hf,
      and_iff_right (JoinedIn.refl (show x ∈ domain f from hf))]
  | cons i is =>
    rw [fromRecord,someF_iff _ full]
    simp only [Formula.Holds,Formula.holds_rename,bindings_iff,reachable_iff full]
    constructor
    · rintro ⟨z,hz,h⟩
      have e : z = x := States.unique (x := z) hz hx (by rwa [tags])
      exact e ▸ h
    exact fun h => ⟨x,hx,h⟩

theorem block_iff (full : ∀ i, i ∈ xs) (tags : r.map Prod.fst = xs)
    (hx : States r x) (hf : f.Holds x) (y : α → ℝ) :
    (block xs f r).Holds y ↔ JoinedIn (domain f) x y := by
  rw [block,fromRecord_iff full tags hx hf,Formula.Holds,and_true]

theorem contrast_iff (full : ∀ i, i ∈ xs) (tags : r.map Prod.fst = xs)
    (hx : States r x) (hf : f.Holds x) (es : List (Expr α)) (y : α → ℝ) :
    (contrast xs f r es).Holds y ↔ JoinedIn (domain f) x y ∧ readings es x ≠ readings es y := by
  rw [contrast,fromRecord_iff full tags hx hf,changes_iff]

assert_kernel_only lift_domain
assert_kernel_only changes_iff
assert_kernel_only reachable_iff
assert_kernel_only fromRecord_iff
assert_kernel_only block_iff
assert_kernel_only contrast_iff
end TetraStereo.Combinatorics.Universal.Choice
