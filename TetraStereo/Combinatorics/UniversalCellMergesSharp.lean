import TetraStereo.Combinatorics.UniversalCellMergesCount
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Set.Card

/-!
# One fewer later merger height than old path classes

Fix the points present at q. At height m, identify two of these points
if they are joined at *every* level above m. The quotient only shrinks
as m increases. Each new merger among old points strictly decreases the
number of classes, even when the merger is not attained at m itself.
-/

namespace TetraStereo.Combinatorics.Universal.Cell
open Set

private theorem quotient_onto {Y : Type} {s t : Setoid Y} (h : s ≤ t) :
    Function.Surjective (Setoid.map_of_le h) := by
  intro a
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
  exact ⟨Quotient.mk s x,rfl⟩

private theorem quotient_drop {Y : Type} {s t : Setoid Y} [Finite (Quotient s)]
    (h : s ≤ t) {x y : Y} (before : ¬s x y) (after : t x y) :
    Nat.card (Quotient t) < Nat.card (Quotient s) := by
  by_contra! le
  have inj := ((quotient_onto h).bijective_of_nat_card_le le).1
  apply before
  have same : Quotient.mk t x = Quotient.mk t y := Quotient.sound after
  have e : Quotient.mk s x = Quotient.mk s y := inj same
  exact Quotient.exact e

variable {X : Type} [TopologicalSpace X] (K : ℝ → Set X)
  (mono : Monotone K) (q : ℝ)

/-- Only levels at or above q are needed for the comparison. -/
private def later (m : ℝ) : Setoid (K q) where
  r x y := ∀ t, q ≤ t → m < t → JoinedIn (K t) x.val y.val
  iseqv := ⟨fun x _ ht _ => JoinedIn.refl (mono ht x.property),
    fun h t ht hmt => (h t ht hmt).symm,
    fun h h' t ht hmt => (h t ht hmt).trans (h' t ht hmt)⟩

include mono in
/-- The bound concerns mergers witnessed among points already present at
q. New classes born later need not obey this budget. -/
theorem jumpsAbove_ncard_le (fin : Finite (ZerothHomotopy (K q))) :
    (jumpsAbove K q).ncard ≤ Nat.card (ZerothHomotopy (K q)) - 1 := by
  let H := jumpsAbove K q
  let P := pathSetoid (K q)
  let R := later K mono q
  let count (m : H) := Nat.card (Quotient (R m))
  haveI old : Finite (Quotient P) := fin
  have refines (m : H) : P ≤ R m := by
    intro x y h t ht _
    exact ((joinedIn_iff_joined x.property y.property).mpr h).mono (mono ht)
  have finite (m : H) : Finite (Quotient (R m)) :=
    Finite.of_surjective _ (quotient_onto (refines m))
  have bounds (m : H) : 0 < count m ∧ count m < Nat.card (ZerothHomotopy (K q)) := by
    obtain ⟨x,hx,y,hy,h⟩ := m.property.2
    constructor
    · exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk (R m) ⟨x,hx⟩⟩,finite m⟩
    · apply quotient_drop (refines m) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩)
      · exact fun e => m.property.1.not_ge
          ((h.2 q).1 ((joinedIn_iff_joined hx hy).mpr e))
      · exact fun t _ ht => (h.2 t).2 ht
  have drops : StrictAnti count := by
    intro a b hab
    haveI := finite a
    obtain ⟨x,hx,y,hy,h⟩ := b.property.2
    have coarser : R a ≤ R b := fun _ _ e t ht hbt => e t ht (lt_trans hab hbt)
    apply quotient_drop coarser (x := ⟨x,hx⟩) (y := ⟨y,hy⟩)
    · obtain ⟨t,ha,hb⟩ := exists_between (show a.val < b.val from hab)
      exact fun e => hb.not_ge ((h.2 t).1 (e t (a.property.1.trans ha).le ha))
    · exact fun t _ ht => (h.2 t).2 ht
  let index (m : H) : Fin (Nat.card (ZerothHomotopy (K q)) - 1) :=
    ⟨count m - 1,by have := bounds m; omega⟩
  have inj : Function.Injective index := by
    intro a b e
    have he : count a - 1 = count b - 1 := congrArg Fin.val e
    have ha := bounds a
    have hb := bounds b
    exact drops.injective (by omega)
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective _ inj).trans_eq (Nat.card_fin _)

assert_kernel_only jumpsAbove_ncard_le

end TetraStereo.Combinatorics.Universal.Cell
