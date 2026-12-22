import Mathlib.Order.Closure
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# A finite anti-exchange closure has a least generator
The ambient type need not be finite. A closure of a finite set is assumed finite.
-/

namespace Replication

open Finset

variable {X : Type*} [DecidableEq X]

/-- Neither of two different points outside the closure can supply the other
when each is adjoined separately to the same reference set. -/
def AntiExchange (c : ClosureOperator (Finset X)) : Prop :=
  ∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
    x ∈ c (insert y A) → y ∈ c (insert x A) → x = y

def extreme (c : ClosureOperator (Finset X)) (D : Finset X) : Finset X :=
  D.filter fun x => x ∉ c (D.erase x)

/-- The least generator is defined by inclusion in *every* generator. -/
def LeastBases (c : ClosureOperator (Finset X)) : Prop :=
  ∀ D, c D = D → ∃ B, c B = D ∧ ∀ A, c A = D → B ⊆ A

variable {c : ClosureOperator (Finset X)}

omit [DecidableEq X] in
lemma smaller_closed {A D : Finset X} (h : A ⊆ D) (hD : c D = D) :
    c A ⊆ D := by
  have m := c.monotone (show A ≤ D from h)
  rw [hD] at m
  exact m

lemma erase_outside (ae : AntiExchange c) {A D : Finset X}
    (hA : c A = A) (hD : c D = D) (h : A ⊂ D) :
    ∃ x ∈ D, x ∉ A ∧ c (D.erase x) = D.erase x := by
  classical
  let P := D.powerset.filter (fun S => A ⊆ S ∧ S ≠ D ∧ c S = S)
  have ap : A ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr h.1, Subset.rfl, ne_of_ssubset h, hA⟩
  obtain ⟨B, hb, m⟩ := exists_max_image P card ⟨A, ap⟩
  obtain ⟨hbD, hab, hne, hc⟩ := mem_filter.mp hb
  have bd := mem_powerset.mp hbD
  have add (y : X) (hy : y ∈ D) (hn : y ∉ B) : c (insert y B) = D := by
    by_contra hd
    have i : insert y B ⊆ D := insert_subset hy bd
    have bs : B ⊆ c (insert y B) :=
      fun z hz => c.le_closure (insert y B) (mem_insert_of_mem hz)
    have cp : c (insert y B) ∈ P :=
      mem_filter.mpr ⟨mem_powerset.mpr (smaller_closed i hD),
        Subset.trans hab bs, hd, c.idempotent _⟩
    have sm : B ⊂ c (insert y B) :=
      ⟨bs, fun back => hn (back (c.le_closure _ (mem_insert_self y B)))⟩
    exact (not_lt_of_ge (m _ cp)) (card_lt_card sm)
  obtain ⟨x, hx, hxb⟩ := exists_mem_notMem_of_card_lt_card
    (card_lt_card (show B ⊂ D from ⟨bd, fun rev => hne (Subset.antisymm bd rev)⟩))
  refine ⟨x, hx, fun ha => hxb (hab ha), ?_⟩
  have e : D.erase x = B := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨ne, hyD⟩ := mem_erase.mp hy
      by_contra hn
      apply ne
      apply ae (A := B)
      · rwa [hc]
      · rwa [hc]
      · rwa [add x hx hxb]
      · rwa [add y hyD hn]
    · intro y hy
      exact mem_erase.mpr ⟨fun he => hxb (he ▸ hy), bd hy⟩
  rwa [e]

lemma extreme_required {D A : Finset X} (ha : c A = D) :
    extreme c D ⊆ A := by
  intro x hx
  obtain ⟨hxd, hxn⟩ := mem_filter.mp hx
  by_contra hn
  have ad : A ⊆ D := ha ▸ c.le_closure A
  have sub : A ⊆ D.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hy), ad hy⟩
  exact hxn (c.monotone (show A ≤ D.erase x from sub) (ha.symm ▸ hxd))

theorem extreme_generates (ae : AntiExchange c) {D : Finset X} (hd : c D = D) :
    c (extreme c D) = D := by
  have sub : c (extreme c D) ⊆ D := smaller_closed (filter_subset _ _) hd
  apply Subset.antisymm sub
  by_contra nh
  obtain ⟨x, hx, n, closed⟩ := erase_outside ae (c.idempotent _) hd ⟨sub, nh⟩
  apply n
  apply c.le_closure
  apply mem_filter.mpr
  refine ⟨hx, ?_⟩
  rw [closed]
  exact notMem_erase _ _

lemma insert_equal_of_mem {A : Finset X} {x y : X} (h : x ∈ c (insert y A)) :
    c (insert x A) ⊆ c (insert y A) := by
  apply smaller_closed _ (c.idempotent _)
  exact insert_subset h (fun _ ha => c.le_closure _ (mem_insert_of_mem ha))

theorem antiExchange_iff_leastBases : AntiExchange c ↔ LeastBases c := by
  constructor
  · intro ae D hd
    exact ⟨_, extreme_generates ae hd, fun _ h => extreme_required h⟩
  · intro h A x y hx _ hxy hyx
    by_contra n
    have he : c (insert y A) = c (insert x A) :=
      Subset.antisymm (insert_equal_of_mem hyx) (insert_equal_of_mem hxy)
    obtain ⟨B, hb, least⟩ := h _ (c.idempotent (insert x A))
    have ba : B ⊆ A := by
      intro z hz
      rcases mem_insert.mp (least _ rfl hz) with zx | za
      · rcases mem_insert.mp (least _ he hz) with zy | za
        · exact (n (zx.symm.trans zy)).elim
        · exact za
      · exact za
    apply hx
    have m := c.monotone (show B ≤ A from ba)
    rw [hb] at m
    exact m (c.le_closure _ (mem_insert_self x A))

#print axioms extreme_generates
#print axioms antiExchange_iff_leastBases

end Replication
