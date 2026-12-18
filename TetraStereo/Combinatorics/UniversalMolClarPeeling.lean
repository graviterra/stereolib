import TetraStereo.Combinatorics.UniversalMolClarTriangle

/-! # Exposed pairs around a protected face

Three choices of a linear functional suffice to find an outside
right vertex with an exposed left neighbour in the full lattice.
The exposed position need not belong to the graph.
-/
namespace TetraStereo.Clar.Hex
open Finset Equiv Matching
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {S : Finset I} {p : Point} {a : Chart E}

theorem double_max (f g : I → ℤ) (n : S.Nonempty) :
    ∃ i ∈ S, (∀ j ∈ S, f j ≤ f i) ∧ (∀ j ∈ S, f j = f i → g j ≤ g i) := by
  obtain ⟨k,hk,m⟩ := S.exists_max_image f n
  obtain ⟨i,hi,d⟩ := (S.filter fun j => f j = f k).exists_max_image g
    ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  exact ⟨i,hi,by rw [e];exact m,fun j hj je => d j (mem_filter.mpr ⟨hj,je.trans e⟩)⟩

def Exposed (a : Chart E) (S : Finset I) (i : I) :=
  ∃ l, Neighbor l (a.R i) ∧ ∀ j ∈ S, Neighbor l (a.R j) → j = i

theorem extreme {k : I} (hk : k ∈ S) (out : ¬Triangle p (a.R k)) :
    ∃ i ∈ S, ¬Triangle p (a.R i) ∧ Exposed a S i := by
  unfold Triangle at *
  by_cases h : (a.R k).1 < p.1
  · obtain ⟨i,hi,m,d⟩ := double_max (fun i => -(a.R i).1) (fun i => -(a.R i).2) ⟨k,hk⟩
    refine ⟨i,hi,by have := m k hk;omega,a.R i,.inl ⟨rfl,rfl⟩,?_⟩
    intro j hj e
    have := m j hj
    unfold Neighbor at e
    have := d j hj (by omega)
    exact a.ri (Prod.ext (by omega) (by omega))
  by_cases l : (a.R k).2 < p.2
  · obtain ⟨i,hi,m,d⟩ := double_max (fun i => -(a.R i).2) (fun i => -(a.R i).1) ⟨k,hk⟩
    refine ⟨i,hi,by have := m k hk;omega,a.R i,.inl ⟨rfl,rfl⟩,?_⟩
    intro j hj e
    have := m j hj
    unfold Neighbor at e
    have := d j hj (by omega)
    exact a.ri (Prod.ext (by omega) (by omega))
  obtain ⟨i,hi,m,d⟩ := double_max (fun i => (a.R i).1+(a.R i).2) (fun i => (a.R i).1) ⟨k,hk⟩
  refine ⟨i,hi,by have := m k hk;omega,east (a.R i),.inr (.inl ⟨rfl,rfl⟩),?_⟩
  intro j hj e
  have := m j hj
  simp only [Neighbor,east] at e
  have := d j hj (by omega)
  exact a.ri (Prod.ext (by omega) (by omega))

theorem neighbors_three {l b c d r : Point} (u : Neighbor l r)
    (v : Neighbor b r) (w : Neighbor c r) (x : Neighbor d r)
    (n : l ≠ b) (m : l ≠ c) (k : l ≠ d) (s : b ≠ c) (t : b ≠ d) : c = d := by
  have f : ({l,b,c,d} : Finset Point) ⊆ {r,east r,north r} := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
    exact ⟨around u,around v,around w,around x⟩
  by_contra ne
  have g := (card_le_card f).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right card_le_two 1))
  simp [n,m,k,s,t,ne] at g

/-- On a permutation of the surviving pairs, an exposed left site
occupied by the matched partner forces the right site in return.
Otherwise it blocks one of the three lattice choices. -/
theorem restrict_choice {i : I} (h : Exposed a S i) (P : Drawing E) (c : I → Bool) :
    ∃ b : Bool, ∀ T : Drawing E, (∀ j, P.val.symm (T.val j) ∈ S ↔ j ∈ S) →
      i ∈ S → P.val i ≠ T.val i → c (P.val.symm (T.val i)) ≠ b := by
  obtain ⟨l,u,ext⟩ := h
  by_cases e : l = a.L (P.val i)
  · refine ⟨false,fun T st hi ne => ?_⟩
    let j := T.val.symm (P.val i)
    have tj : T.val j = P.val i := T.val.apply_symm_apply _
    have hj : j ∈ S := (st j).mp (by rw [tj,P.val.symm_apply_apply];exact hi)
    have ji := ext j hj (by rw [e,← tj];exact a.near _ _ (T.property _))
    exact (ne (tj.symm.trans (congrArg T.val ji))).elim
  have ex (j : I) (hj : j ∈ S) (ne : P.val i ≠ P.val j) : l ≠ a.L (P.val j) := by
    intro he
    exact ne (congrArg P.val (ext j hj (by rw [he];exact a.near _ _ (P.property j))).symm)
  by_cases alt : ∃ j ∈ S, P.val i ≠ P.val j ∧ E i (P.val j)
  · obtain ⟨j,hj,nj,ej⟩ := alt
    refine ⟨!(c j),fun T st hi ne => ?_⟩
    have v := (st i).mpr hi
    have r := ex _ v (by simpa)
    rw [P.val.apply_symm_apply] at r
    have t := a.li (neighbors_three u (a.near _ _ (P.property i)) (a.near _ _ ej)
      (a.near _ _ (T.property i)) e (ex j hj nj) r (a.li.ne nj) (a.li.ne ne))
    rw [← t,P.val.symm_apply_apply]
    simp
  · refine ⟨false,fun T st hi ne => ?_⟩
    exact (alt ⟨_,(st i).mpr hi,by simpa,by rw [P.val.apply_symm_apply];exact T.property i⟩).elim

assert_kernel_only extreme
assert_kernel_only restrict_choice
end
end TetraStereo.Clar.Hex
