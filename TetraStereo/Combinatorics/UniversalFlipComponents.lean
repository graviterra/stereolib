import TetraStereo.Combinatorics.UniversalFlipNetwork
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exact path-component count

A locked cell has no admissible planar state anywhere in the whole
network. Its sign is a binary label on path components. These labels
are independent, and together they separate all path components.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Tree
open Set
noncomputable section

variable {A : Type} {B : List (Block A)} {R : Set (State A)}

def Locks (B : List (Block A)) (R : Set (State A)) : Set (Block A) :=
  {e | e ∈ B ∧ ∀ z ∈ R, volume z e ≠ 0}

theorem locks_finite (B : List (Block A)) (R : Set (State A)) : (Locks B R).Finite :=
  (List.finite_toSet B).subset (fun _ h => h.1)

def code (B : List (Block A)) (R : Set (State A)) (p : R) (e : Locks B R) : Bool :=
  decide (0 < volume p.val e.val)

private theorem same_bit {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    decide (0 < x) = decide (0 < y) ↔ 0 ≤ x*y := by
  rcases lt_or_gt_of_ne hx with x0|x0 <;> rcases lt_or_gt_of_ne hy with y0|y0
  · simp [not_lt.mpr x0.le,not_lt.mpr y0.le,mul_nonneg_of_nonpos_of_nonpos x0.le y0.le]
  · simp [not_lt.mpr x0.le,y0,not_le.mpr (mul_neg_of_neg_of_pos x0 y0)]
  · simp [not_lt.mpr y0.le,x0,not_le.mpr (mul_neg_of_pos_of_neg x0 y0)]
  simp [x0,y0,mul_nonneg x0.le y0.le]

theorem code_iff (tree : Built B) (conv : Along B R) (safe : ∀ p ∈ R, Regular B p)
    (p q : R) : code B R p = code B R q ↔ Joined p q := by
  rw [← joinedIn_iff_joined p.property q.property,network tree conv safe p.property q.property]
  constructor
  · intro h e he neg
    by_contra! bad
    let i : Locks B R := ⟨e,he,bad⟩
    exact (not_le.mpr neg) ((same_bit (bad _ p.property) (bad _ q.property)).mp (congrFun h i))
  intro h
  funext i
  apply (same_bit (i.property.2 _ p.property) (i.property.2 _ q.property)).mpr
  by_contra! neg
  obtain ⟨z,hz,flat⟩ := h _ i.property.1 neg
  exact i.property.2 z hz flat

theorem code_onto (tree : Built B) (conv : Along B R) (safe : ∀ p ∈ R, Regular B p)
    (start : R.Nonempty) : Function.Surjective (code B R) := by
  classical
  intro label
  let b (e : Block A) := if h : e ∈ Locks B R then label ⟨e,h⟩ else false
  obtain ⟨p,hp⟩ := start
  obtain ⟨z,hz,mark⟩ := conv.remark tree safe p hp b
  refine ⟨⟨z,hz⟩,?_⟩
  funext i
  have sign := (mark i.val i.property.1).1
  have ne := i.property.2 z hz
  simp only [Marked,b,dif_pos i.property] at sign
  change decide (0 < volume z i.val) = label i
  cases eq : label i
  · rw [eq] at sign
    exact decide_eq_false (not_lt.mpr sign)
  rw [eq] at sign
  exact decide_eq_true (lt_of_le_of_ne sign ne.symm)

theorem component_equiv (tree : Built B) (conv : Along B R) (safe : ∀ p ∈ R, Regular B p)
    (start : R.Nonempty) :
    Nonempty (ZerothHomotopy R ≃ (Locks B R → Bool)) := by
  let f : ZerothHomotopy R → (Locks B R → Bool) :=
    Quotient.lift (s := pathSetoid R) (code B R)
      (fun x y h => (code_iff tree conv safe x y).mpr h)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun p q h => Quotient.sound ?_
    exact (code_iff tree conv safe p q).mp h
  intro b
  obtain ⟨p,hp⟩ := code_onto tree conv safe start b
  exact ⟨Quotient.mk (pathSetoid R) p,hp⟩

theorem component_count (tree : Built B) (conv : Along B R) (safe : ∀ p ∈ R, Regular B p)
    (start : R.Nonempty) :
    Nat.card (ZerothHomotopy R) = 2 ^ (Locks B R).ncard := by
  haveI := (locks_finite B R).to_subtype
  obtain ⟨e⟩ := component_equiv tree conv safe start
  rw [Nat.card_congr e,Nat.card_fun]
  simp [Set.ncard]

assert_kernel_only code_iff
assert_kernel_only code_onto
assert_kernel_only component_equiv
assert_kernel_only component_count

end
end TetraStereo.Combinatorics.Universal.Flip.Tree
