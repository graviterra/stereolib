import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Graviterra — ranked back-and-forth with uncountable test families

A partial match passes tests on every finite list of its pairs. A proposed
extension can fail at some finite parameter list with a positive deficit.
A finite sum bound for the deficits, separately at each parameter list,
gives the extension property. We obtain a total match by recursion on the
initial ordinal, without regularity assumptions on the cardinal.

The ranked geometric production of the candidates is a separate input.
-/

noncomputable section
namespace Graviterra.ScalarMatch

open Cardinal Function Set
open scoped Cardinal

variable {X Y I : Type} {κ : Cardinal}

/-- The number of parameters may approach κ. Each list excludes only
countably many proposals, even though the test family need not be countable. -/
theorem avoid {S : Type} (hκ : ℵ₀ < κ) (hs : #S < κ) (hi : #I = κ)
    (d : List S → I → ℝ) (hd : ∀ l, 0 ≤ d l)
    (budget : ∀ l, ∀ F : Finset I, ∑ i ∈ F, d l i ≤ (l.length : ℝ) + 1) :
    ∃ i, ∀ l, d l i = 0 := by
  let bad (l : List S) := Function.support (d l)
  have hc (l : List S) : #(bad l) ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr (summable_of_sum_le (hd l) (budget l)).countable_support
  have hlt : #(⋃ l, bad l) < κ :=
    (mk_iUnion_le bad).trans_lt (Cardinal.mul_lt_of_lt hκ.le
      ((mk_list_le_max S).trans_lt (max_lt hκ hs)) ((ciSup_le hc).trans_lt hκ))
  by_contra! h
  have hu : (⋃ l, bad l) = Set.univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨l, hl⟩ := h i
    exact mem_iUnion.mpr ⟨l, hl⟩
  rw [hu, mk_univ, hi] at hlt
  exact lt_irrefl _ hlt

variable (test : List (X × Y) → Prop)

def good (s : Set (X × Y)) : Prop :=
  ∀ l, (∀ v ∈ l, v ∈ s) → test l

def covers : X ⊕ Y → X × Y → Prop
  | .inl x, p => p.1 = x
  | .inr y, p => p.2 = y

structure Candidates (κ : Cardinal) : Prop where
  empty : test []
  size : #(X ⊕ Y) ≤ κ
  uncountable : ℵ₀ < κ
  propose : ∀ s : Set (X × Y), #s < κ → good test s → ∀ a : X ⊕ Y,
    ∃ (p : κ.ord.ToType → X × Y) (d : List s → κ.ord.ToType → ℝ),
      (∀ i, covers a (p i)) ∧ (∀ l, 0 ≤ d l) ∧
      (∀ l, ∀ F : Finset κ.ord.ToType, ∑ i ∈ F, d l i ≤ (l.length : ℝ) + 1) ∧
      ∀ i, (∀ l, d l i = 0) → good test (insert (p i) s)

theorem extend (H : Candidates test κ) (s : Set (X × Y)) (hs : #s < κ)
    (hg : good test s) (a : X ⊕ Y) :
    ∃ p, covers a p ∧ good test (insert p s) := by
  obtain ⟨p, d, hp, hd, hb, hg'⟩ := H.propose s hs hg a
  obtain ⟨i, hi⟩ := avoid H.uncountable hs (mk_ord_toType κ) d hd hb
  exact ⟨p i, hp i, hg' i hi⟩

/-- A finite nonempty list of positions in a well order has a last position. -/
lemma bounded_list {α β : Type} [LinearOrder α] (p : α → β)
    {s : Set α} (l : List β) (hl : ∀ v ∈ l, ∃ j ∈ s, p j = v) :
    l = [] ∨ ∃ i ∈ s, ∀ v ∈ l, ∃ j ≤ i, p j = v := by
  induction l with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    right
    obtain ⟨i, hi, he⟩ := hl v (List.mem_cons_self ..)
    rcases ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) with hz | ⟨k, hk, ht⟩
    · subst vs
      refine ⟨i, hi, ?_⟩
      intro w hw
      exact ⟨i, le_rfl, he.trans (List.mem_singleton.mp hw).symm⟩
    · refine ⟨max i k, ?_, ?_⟩
      · rcases le_total i k with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact ⟨i, le_max_left .., he⟩
      obtain ⟨j, hj, he'⟩ := ht w h
      exact ⟨j, hj.trans (le_max_right ..), he'⟩

def prev {α β : Type} [LinearOrder α] (p : α → β) (i : α) : Set β :=
  range fun j : Iio i => p j.val

lemma good_range {α : Type} [LinearOrder α] (p : α → X × Y)
    (z : test []) (s : Set α)
    (step : ∀ i ∈ s, good test (insert (p i) (prev p i))) :
    good test (p '' s) := by
  intro l h
  rcases bounded_list p (s := s) l h with hz | ⟨i, hi, hle⟩
  · exact hz.symm ▸ z
  apply step i hi
  intro v hv
  obtain ⟨j, hj, he⟩ := hle v hv
  rcases hj.eq_or_lt with hji | hji
  · subst j
    exact mem_insert_iff.mpr (Or.inl he.symm)
  exact mem_insert_of_mem _ ⟨⟨j, hji⟩, he⟩

/-- Requests on both sides are interleaved in a single initial ordinal. -/
theorem total [Nonempty X] [Nonempty Y] (H : Candidates test κ) :
    ∃ s : Set (X × Y), good test s ∧
      (∀ x, ∃ y, (x, y) ∈ s) ∧ (∀ y, ∃ x, (x, y) ∈ s) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (H.size.trans_eq (mk_ord_toType κ).symm)
  let req := Function.invFun e
  have sur : Surjective req := (leftInverse_invFun e.injective).surjective
  let pick (a : X ⊕ Y) (s : Set (X × Y)) : X × Y :=
    if h : #s < κ ∧ good test s then (extend test H s h.1 h.2 a).choose
    else Classical.arbitrary _
  let step (i : κ.ord.ToType) (f : ∀ j : κ.ord.ToType, j < i → X × Y) : X × Y :=
    pick (req i) (range fun j : Iio i => f j j.property)
  let p : κ.ord.ToType → X × Y :=
    wellFounded_lt.fix (C := fun _ => X × Y) step
  have recstep (i : κ.ord.ToType) :
      covers (req i) (p i) ∧ good test (insert (p i) (prev p i)) := by
    apply wellFounded_lt.induction i
    · intro i ih
      have hs : #(prev p i) < κ := mk_range_le.trans_lt (mk_Iio_ord_toType i)
      have hg : good test (prev p i) := by
        have hprev : prev p i = p '' Iio i := by rw [image_eq_range]; rfl
        rw [hprev]
        exact good_range test p H.empty _ (fun j hj => (ih j (mem_Iio.mp hj)).2)
      have eq : p i = pick (req i) (prev p i) := by
        exact wellFounded_lt.fix_eq step i
      rw [eq]
      unfold pick
      rw [dif_pos (And.intro hs hg)]
      exact (extend test H _ hs hg _).choose_spec
  refine ⟨range p, ?_, ?_, ?_⟩
  · rw [← image_univ]
    exact good_range test p H.empty Set.univ (fun i _ => (recstep i).2)
  · intro x
    obtain ⟨i, hi⟩ := sur (.inl x)
    have h := (recstep i).1
    rw [hi] at h
    exact ⟨(p i).2, i, Prod.ext h rfl⟩
  · intro y
    obtain ⟨i, hi⟩ := sur (.inr y)
    have h := (recstep i).1
    rw [hi] at h
    exact ⟨(p i).1, i, Prod.ext rfl h⟩

variable {K : Type} [Field K] [AddCommGroup X] [AddCommGroup Y]
variable [Module K X] [Module K Y]

/-- Equality, addition and scalar multiplication are among the tests. -/
structure LinearTests (K : Type) [Field K] [Module K X] [Module K Y] : Prop where
  eqn : ∀ a b, test [a,b] → (a.1 = b.1 ↔ a.2 = b.2)
  add : ∀ a b c, test [a,b,c] → a.1 + b.1 = c.1 → a.2 + b.2 = c.2
  smul : ∀ (k : K) a b, test [a,b] → k • a.1 = b.1 → k • a.2 = b.2

theorem lift_match (H : Candidates test κ) (L : LinearTests test K) :
    ∃ g : X ≃ₗ[K] Y, good test (range fun x => (x, g x)) := by
  obtain ⟨s, hs, left, right⟩ := total test H
  choose f hf using left
  have hp (x x' : X) : test [(x,f x),(x',f x')] :=
    hs _ (by simp [hf])
  have inj : Injective f := fun x x' h => (L.eqn _ _ (hp x x')).2 h
  have onto : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := right y
    have h := hs [(x,f x),(x,y)] (by simp [hf, hx])
    exact ⟨x, (L.eqn _ _ h).1 rfl⟩
  let g : X ≃ₗ[K] Y :=
    { Equiv.ofBijective f ⟨inj, onto⟩ with
      map_add' := fun x z =>
        (L.add (x,f x) (z,f z) (x+z,f (x+z)) (hs _ (by simp [hf])) rfl).symm
      map_smul' := fun k x =>
        (L.smul k (x,f x) (k • x, f (k • x)) (hp _ _) rfl).symm }
  refine ⟨g, ?_⟩
  intro l hl
  apply hs
  intro v hv
  obtain ⟨x, rfl⟩ := hl v hv
  exact hf x

theorem simultaneous {J : Type} (H : Candidates test κ) (L : LinearTests test K)
    (A : J → X → X) (B : J → Y → Y)
    (graph : ∀ (j : J) a b, test [a,b] → A j a.1 = b.1 → B j a.2 = b.2) :
    ∃ g : X ≃ₗ[K] Y, good test (range fun x => (x, g x)) ∧
      ∀ j x, g (A j x) = B j (g x) := by
  obtain ⟨g, hg⟩ := lift_match test H L
  refine ⟨g, hg, fun j x => ?_⟩
  exact (graph j (x,g x) (A j x, g (A j x))
    (hg _ (by simp [Set.mem_range])) rfl).symm

#print axioms avoid
#print axioms extend
#print axioms total
#print axioms lift_match
#print axioms simultaneous

end Graviterra.ScalarMatch
