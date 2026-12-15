import TetraStereo.Combinatorics.UniversalQuantified

/-!
# Quantifier elimination for a single consistent selection

A challenger can change every hidden coordinate but must retain all
public parameters. Compare tuples lexicographically in a supplied order.
One elimination suffices to exclude all better challengers.
-/
namespace TetraStereo.Combinatorics.Universal.Binary

namespace Select
variable {X P : Type}

def ahead (x y : X → ℝ) : List X → Prop
  | [] => False
  | i::is => y i < x i ∨ (y i = x i ∧ ahead x y is)

def first (S : Set (X → ℝ)) (xs : List X) (x : X → ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ ahead y x xs

theorem agree {x y : X → ℝ} (xs : List X)
    (h : ¬ ahead x y xs) (k : ¬ ahead y x xs) : ∀ i ∈ xs, x i = y i := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have e : x i = y i := le_antisymm (le_of_not_gt fun l => h (.inl l))
      (le_of_not_gt fun l => k (.inl l))
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact e
    exact ih (fun l => h (.inr ⟨e.symm,l⟩)) (fun l => k (.inr ⟨e,l⟩)) _ m

theorem unique {xs : List X} {S : Set (X → ℝ)} {x y : X → ℝ}
    (full : ∀ i, i ∈ xs) (h : first S xs x) (k : first S xs y) : x = y :=
  funext fun i => agree xs (k.2 x h.1) (h.2 y k.1) i (full i)

def test (l r : X → Expr P) : List X → Formula P
  | [] => .bot
  | i::is => .or (.lt (r i) (l i)) (.and (.eq (r i) (l i)) (test l r is))

theorem test_iff (l r : X → Expr P) (ρ : P → ℝ) (xs : List X) :
    (test l r xs).Holds ρ ↔ ahead (fun i => (l i).eval ρ) (fun i => (r i).eval ρ) xs := by
  induction xs <;> simp_all [test,ahead]

def fiber (f : Formula (X ⊕ P)) (p : P → ℝ) : Set (X → ℝ) :=
  {x | f.Holds (Sum.elim x p)}

variable [DecidableEq X] [DecidableEq P]

def best (xs : List X) (f : Formula (X ⊕ P)) : Formula (X ⊕ P) :=
  let j : X ⊕ P → X ⊕ (X ⊕ P) := Sum.map id Sum.inr
  let l : X → Expr (X ⊕ (X ⊕ P)) := fun i => .var (.inl i)
  let r : X → Expr (X ⊕ (X ⊕ P)) := fun i => .var (.inr (.inl i))
  let beat := (f.rename j).and (test l r xs)
  f.and (.not ((project (xs.map Sum.inl) beat).rename (Sum.elim Sum.inl id)))

theorem best_iff (xs : List X) (full : ∀ i, i ∈ xs)
    (f : Formula (X ⊕ P)) (p : P → ℝ) (x : X → ℝ) :
    x ∈ fiber (best xs f) p ↔ first (fiber f p) xs x := by
  simp only [fiber,Set.mem_setOf_eq,best,Formula.Holds,Formula.holds_rename,
    project_iff,test_iff,Expr.eval,first]
  apply and_congr_right
  intro _
  constructor
  · intro blocked y hy win
    apply blocked
    refine ⟨Sum.elim y (Sum.elim x p),?_,?_,win⟩
    · rintro (i|v) m
      · exact (m (List.mem_map.mpr ⟨i, full _,rfl⟩)).elim
      rfl
    have e : (Sum.elim y (Sum.elim x p) ∘ Sum.map (id : X → X) (Sum.inr : P → X ⊕ P)) = Sum.elim y p := by
      funext i; cases i <;> rfl
    rwa [e]
  · rintro stop ⟨z,h,hf,win⟩
    have eq (i : X ⊕ P) : z (.inr i) = Sum.elim x p i := h _ (by simp)
    let y : X → ℝ := fun i => z (.inl i)
    apply stop y
    · have e : (Sum.elim y p) = z ∘ Sum.map (id : X → X) (Sum.inr : P → X ⊕ P) := by
        funext i
        cases i with
        | inl j => rfl
        | inr j => exact (eq (.inr j)).symm
      rwa [e]
    have ey : (fun i => z (.inr (.inl i))) = x := funext fun i => eq (.inl i)
    rwa [ey] at win

assert_kernel_only unique
assert_kernel_only best_iff
end Select
end TetraStereo.Combinatorics.Universal.Binary
