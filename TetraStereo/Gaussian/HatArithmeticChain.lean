import Mathlib.Data.Finite.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Graviterra — recovering a finite family of comparable sets

A finite family in a chain of nonempty subsets is recovered, including
all multiplicities, by the number of sets accepting each point. Two test
points suffice for the multiplicity of a given proper set.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Chain

open Set Function

variable {I V : Type} [Fintype I] (K : I → Set V) (t : Set V)

def Comparable (K : I → Set V) := ∀ i j, K i ⊆ K j ∨ K j ⊆ K i

lemma probe (hc : Comparable K) (ht : t.Nonempty) :
    ∃ x ∈ t, ∀ i, x ∈ K i ↔ t ⊆ K i := by
  classical
  have step (s : Finset I) : ∃ x ∈ t, ∀ i ∈ s, x ∈ K i → t ⊆ K i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := ht
      exact ⟨x,hx,fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert j s _ ih =>
      obtain ⟨x,hx,h⟩ := ih
      by_cases e : x ∈ K j → t ⊆ K j
      · exact ⟨x,hx,fun i hi => (Finset.mem_insert.mp hi).elim (fun eq => eq.symm ▸ e) (h i)⟩
      obtain ⟨hj,hj'⟩ := Classical.not_imp.mp e
      obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hj'
      refine ⟨y,hy,fun i hi h' => ?_⟩
      have he : i ≠ j := fun h => hy' (h ▸ h')
      apply h i ((Finset.mem_insert.mp hi).resolve_left he)
      exact ((hc i j).resolve_left fun l => hy' (l h')) hj
  obtain ⟨x,hx,e⟩ := step Finset.univ
  exact ⟨x,hx,fun i => ⟨e i (Finset.mem_univ _),fun h => h hx⟩⟩

lemma difference (h : ∀ i, K i ⊆ t ∨ t ⊆ K i) {x y : V}
    (hx : ∀ i, x ∈ K i ↔ t ⊆ K i) (hy : ∀ i, y ∈ K i ↔ ¬ K i ⊆ t) :
    Nat.card {i // x ∈ K i} = Nat.card {i // K i = t} + Nat.card {i // y ∈ K i} := by
  let f : {i // K i = t} ⊕ {i // y ∈ K i} → {i // x ∈ K i} :=
    Sum.elim (fun i => ⟨i.val,(hx _).mpr i.property.symm.subset⟩)
      (fun i => ⟨i.val,(hx _).mpr ((h _).resolve_left ((hy _).mp i.property))⟩)
  have no (i : {i // K i = t}) (j : {i // y ∈ K i}) : i.val ≠ j.val := by
    intro e
    exact (hy _).mp j.property (by rw [← e,i.property])
  have hi : Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun c : {i // x ∈ K i} => c.val) e))
    · exact (no a b (congrArg Subtype.val e)).elim
    · exact (no b a (congrArg Subtype.val e.symm)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun c : {i // x ∈ K i} => c.val) e))
  have hs : Surjective f := by
    rintro ⟨i,hi⟩
    by_cases e : K i ⊆ t
    · exact ⟨Sum.inl ⟨i,Set.Subset.antisymm e ((hx i).mp hi)⟩,rfl⟩
    exact ⟨Sum.inr ⟨i,(hy i).mpr e⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans Nat.card_sum

theorem recover (L : I → Set V) (hc : Comparable (Sum.elim K L))
    (hne : ∀ i, (Sum.elim K L i).Nonempty)
    (hs : ∀ x, Nat.card {i // x ∈ K i} = Nat.card {i // x ∈ L i}) :
    ∃ e : I ≃ I, ∀ i, L (e i) = K i := by
  classical
  let M := Sum.elim K L
  have same (T : Set V) : Nat.card {i // K i = T} = Nat.card {i // L i = T} := by
    by_cases ht : ∃ j, M j = T
    · obtain ⟨j,rfl⟩ := ht
      obtain ⟨x,_,hx⟩ := probe M _ hc (hne j)
      by_cases e : M j = univ
      · have he (i) : x ∈ M i ↔ M i = M j := by
          have hx' : ∀ i, x ∈ M i ↔ M j ⊆ M i := hx
          rw [hx',e]
          exact ⟨fun h => Set.Subset.antisymm (subset_univ _) h,fun h => h.symm.subset⟩
        have a : {i | x ∈ K i} = {i | K i = M j} := Set.ext fun i => he (Sum.inl i)
        have b : {i | x ∈ L i} = {i | L i = M j} := Set.ext fun i => he (Sum.inr i)
        exact (congrArg (fun A : Set I => Nat.card A) a).symm.trans
          ((hs x).trans (congrArg (fun A : Set I => Nat.card A) b))
      have cm : Comparable (fun i => (M i)ᶜ) := fun i k =>
        (hc k i).imp compl_subset_compl.mpr compl_subset_compl.mpr
      obtain ⟨y,_,hy⟩ := probe _ _ cm (Set.nonempty_compl.mpr e)
      have h (i) : y ∈ M i ↔ ¬ M i ⊆ M j := by
        rw [← compl_subset_compl,← hy i,mem_compl_iff,not_not]
      have a := difference K (M j) (fun i => hc (Sum.inl i) j)
        (x := x) (y := y) (fun i => hx (Sum.inl i)) (fun i => h (Sum.inl i))
      have b := difference L (M j) (fun i => hc (Sum.inr i) j)
        (x := x) (y := y) (fun i => hx (Sum.inr i)) (fun i => h (Sum.inr i))
      rw [hs x,hs y,b] at a
      exact (Nat.add_right_cancel a).symm
    letI : IsEmpty {i // K i = T} := ⟨fun i => ht ⟨Sum.inl i.val,i.property⟩⟩
    letI : IsEmpty {i // L i = T} := ⟨fun i => ht ⟨Sum.inr i.val,i.property⟩⟩
    simp
  let f (T) := (Finite.card_eq.mp (same T)).some
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

#print axioms probe
#print axioms difference
#print axioms recover

end Graviterra.Hat.Arithmetic.Chain
