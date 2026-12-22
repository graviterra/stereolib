import TetraStereo.Replication.AuxiliaryStability
import TetraStereo.Replication.AuxiliaryLabels

/-!
Each wrong query can save at most one point. This budget is attained
by omitting positive cells. Each query is a disjunction of the signed
convex-hull membership tests determined by the same normal.
-/
noncomputable section
namespace Replication.Auxiliary
open Finset

abbrev Slot (k : ℕ) := (Fin k → ℕ) × ℕ

variable {k m : ℕ}

/-- Agreement with the specified answers outside a finite exceptional set. -/
def exceptAt (B : Finset (Cell k m)) (Q : Finset (Ambient k)) (E : Finset (Slot k)) : Prop :=
  ∀ u : Fin k → ℕ, (∀ i, u i < 2*m) → ∀ b : ℕ, b ≤ 1 → (u,b) ∉ E →
    (detected (query u b) Q ↔ b = 0 ∧ ∃ a ∈ B, u = level a)

private def middle (a : Cell k m) (i : Fin k) :=
  Function.update (level a) i (level a i + 1)

private theorem inj_level {a c : Cell k m} (eq : level a = level c) : a = c := by
  funext i
  have h := congrFun eq i
  unfold level at h
  exact Fin.ext (by omega)

private theorem not_level (a c : Cell k m) (i : Fin k) : middle a i ≠ level c := by
  intro eq
  have hi := congrFun eq i
  rw [middle, Function.update_self] at hi
  unfold level at hi
  omega

private theorem inj_middle {a c : Cell k m} {i j : Fin k} (eq : middle a i = middle c j) :
    a = c ∧ i = j := by
  have ij : i = j := by
    by_contra h
    have hi := congrFun eq i
    rw [middle, middle, Function.update_self, Function.update_of_ne h] at hi
    unfold level at hi
    omega
  subst j
  refine ⟨inj_level ?_, rfl⟩
  funext t
  have ht := congrFun eq t
  by_cases h : t = i
  · subst t
    rw [middle, middle, Function.update_self, Function.update_self] at ht
    omega
  · rw [middle, middle, Function.update_of_ne h, Function.update_of_ne h] at ht
    exact ht

private def link (z : Cell k m ⊕ (Cell k m × Cell k m)) (p : Slot k) : Prop :=
  match z with
  | .inl a => p.1 = level a
  | .inr (a,c) => ∃ i, p.1 = middle a i ∧
      level c = Function.update (level a) i (level a i + 2)

private theorem link_unique {z t : Cell k m ⊕ (Cell k m × Cell k m)} {p : Slot k}
    (hz : link z p) (ht : link t p) : z = t := by
  rcases z with a | ⟨a,c⟩ <;> rcases t with x | ⟨x,y⟩ <;> simp only [link] at hz ht
  · exact congrArg _ (inj_level (hz.symm.trans ht))
  · obtain ⟨i, hi, _⟩ := ht
    exact (not_level x a i (hi.symm.trans hz)).elim
  · obtain ⟨i, hi, _⟩ := hz
    exact (not_level a x i (hi.symm.trans ht)).elim
  · obtain ⟨i, hi, hc⟩ := hz
    obtain ⟨j, hj, hy⟩ := ht
    obtain ⟨rfl, rfl⟩ := inj_middle (hi.symm.trans hj)
    have hcy := inj_level (hc.trans hy.symm)
    rw [hcy]

theorem error_bound {B : Finset (Cell k m)} {Q : Finset (Ambient k)} {E : Finset (Slot k)}
    (he : exceptAt B Q E) : B.card ≤ Q.card + E.card := by
  classical
  let S := B.filter fun a => ∃ b : ℕ, (level a,b) ∈ E
  let D := (univ : Finset (Cell k m × Cell k m)).filter fun d => faultyEdge Q d.1 d.2
  have hs (a : Cell k m) (ha : a ∈ B) (hn : a ∉ S) :
      detected (query (level a) 0) Q ∧ ¬detected (query (level a) 1) Q := by
    have valid (i : Fin k) : level a i < 2*m := by unfold level; omega
    have ok (b : ℕ) : (level a,b) ∉ E := fun h => hn (mem_filter.mpr ⟨ha,b,h⟩)
    rw [he _ valid 0 (by decide) (ok 0), he _ valid 1 le_rfl (ok 1)]
    exact ⟨⟨rfl,a,ha,rfl⟩, fun h => one_ne_zero h.1⟩
  have hd (l h : Cell k m) (f : faultyEdge Q l h) : (l,h) ∈ D :=
    mem_filter.mpr ⟨mem_univ _,f⟩
  have hc := robust_cost hs hd
  have token (t : S ⊕ D) : ∃ p : E, link (Sum.map Subtype.val Subtype.val t) p.val := by
    rcases t with ⟨a,ha⟩ | ⟨⟨a,c⟩,hd'⟩
    · obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
      exact ⟨⟨(level a,b),hb⟩,rfl⟩
    · obtain ⟨i,hu,hq⟩ := (mem_filter.mp hd').2
      change level c = Function.update (level a) i (level a i + 2) at hu
      have hv (j : Fin k) : middle a i j < 2*m := by
        by_cases hj : j = i
        · subst j
          have hi := congrFun hu i
          rw [Function.update_self] at hi
          rw [middle, Function.update_self]
          unfold level at hi ⊢
          omega
        · rw [middle, Function.update_of_ne hj]
          unfold level
          omega
      have bad : (middle a i, 0) ∈ E := by
        by_contra hn
        obtain ⟨_, d, _, eq⟩ := (he _ hv 0 (by decide) hn).mp hq
        exact not_level a d i eq
      exact ⟨⟨(middle a i,0),bad⟩,i,rfl,hu⟩
  choose f hf using token
  have hin : Function.Injective f := by
    intro s t eq
    have h := hf s
    rw [eq] at h
    have heq := link_unique h (hf t)
    rcases s with ⟨a,ha⟩ | ⟨a,ha⟩ <;> rcases t with ⟨b,hb⟩ | ⟨b,hb⟩ <;>
      simp at heq ⊢ <;> exact heq
  have bound : S.card + D.card ≤ E.card := by
    simpa using Fintype.card_le_of_injective f hin
  omega

/-- Optimal number of freely positioned auxiliaries at a given error budget. -/
theorem error_cost (hk : 0 < k) (B : Finset (Cell k m)) (s : ℕ) :
    IsLeast {r : ℕ | ∃ Q : Finset (Ambient k), Q.card = r ∧
      Disjoint (labels k m : Set (Ambient k)) (convexHull ℝ (Q : Set (Ambient k))) ∧
      ∃ E : Finset (Slot k), E.card ≤ s ∧ exceptAt B Q E} (B.card - s) := by
  classical
  constructor
  · obtain ⟨C, hsub, hc⟩ := exists_subset_card_eq (Nat.sub_le B.card s)
    let E := (B \ C).image fun a => (level a, (0 : ℕ))
    have he : E.card ≤ s := by
      have eq := card_sdiff_add_card_eq_card hsub
      exact card_image_le.trans (by omega)
    refine ⟨supplied C, (supplied_card C).trans hc, labels_outside hk C, E, he, ?_⟩
    intro u hu b hb hn
    rw [supplied_realizes C u hu b hb]
    constructor
    · rintro ⟨rfl, a, ha, rfl⟩
      exact ⟨rfl, a, hsub ha, rfl⟩
    · rintro ⟨rfl, a, ha, rfl⟩
      refine ⟨rfl, a, ?_, rfl⟩
      by_contra hna
      exact hn (mem_image.mpr ⟨a, mem_sdiff.mpr ⟨ha,hna⟩,rfl⟩)
  · rintro r ⟨Q, rfl, _, E, hE, he⟩
    have h := error_bound he
    omega

#print axioms error_bound
#print axioms error_cost

end Replication.Auxiliary
