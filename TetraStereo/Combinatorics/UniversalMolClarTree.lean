import TetraStereo.Combinatorics.UniversalMolClarPairRows

/-! # Selecting a rooted comparison tree

Only the propagation principle along the selected arcs and the
edge count are needed. The construction grows a set by one edge
across its boundary until it contains every vertex.
-/
namespace TetraStereo.Clar.Comparison
open Finset Relation
open scoped Classical
noncomputable section
variable {D : Type*} {R : D → D → Prop}

def Reaches (T : Finset (D × D)) (r : D) (U : Finset D) :=
  ∀ f : D → Prop, f r → (∀ e ∈ T, f e.1 → f e.2) → ∀ j ∈ U, f j

def Admissible (R : D → D → Prop) (r : D) (U : Finset D) :=
  r ∈ U ∧ ∃ T : Finset (D × D), T.card + 1 ≤ U.card ∧
    (∀ e ∈ T, R e.1 e.2) ∧ Reaches T r U

theorem boundary (symm : ∀ i j, R i j → R j i)
    {r v : D} (path : EqvGen R r v) {U : Finset D} (hr : r ∈ U) (hv : v ∉ U) :
    ∃ i ∈ U, ∃ j ∉ U, R i j := by
  by_contra! cut
  have st {x y} (e : R x y) (h : x ∈ U) : y ∈ U := by_contra fun n => cut x h y n e
  have prop : r ∈ U ↔ v ∈ U := by
    clear hr hv
    induction path with
    | rel x y e => exact ⟨st e,st (symm _ _ e)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ g h => exact g.trans h
  exact hv (prop.mp hr)

variable [Fintype D]

theorem select (r : D) (symm : ∀ i j, R i j → R j i) (reach : ∀ j, EqvGen R r j) :
    ∃ T : Finset (D × D), T.card ≤ Fintype.card D - 1 ∧
      (∀ e ∈ T, R e.1 e.2) ∧ Reaches T r univ := by
  let pool := univ.filter (Admissible R r)
  have start : ({r} : Finset D) ∈ pool := by
    refine mem_filter.mpr ⟨mem_univ _,by simp,∅,by simp,by simp,?_⟩
    intro f fr _ j hj
    rwa [mem_singleton.mp hj]
  obtain ⟨U,hu,m⟩ := pool.exists_max_image card ⟨_,start⟩
  obtain ⟨hr,T,b,t,g⟩ := (mem_filter.mp hu).2
  have all : U = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra n
    obtain ⟨i,hi,j,hj,e⟩ := boundary symm (reach v) hr n
    have add : insert j U ∈ pool := by
      refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem hr,insert (i,j) T,?_,?_,?_⟩
      · have := card_insert_le (i,j) T
        rw [card_insert_of_notMem hj]
        omega
      · intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact e
        exact t _ h
      · intro f fr step k hk
        have old := g f fr (fun l hl => step l (mem_insert_of_mem hl))
        rcases mem_insert.mp hk with rfl | h
        · exact step _ (mem_insert_self _ _) (old i hi)
        exact old k h
    have h := m _ add
    rw [card_insert_of_notMem hj] at h
    omega
  rw [all,card_univ] at b
  exact ⟨T,by omega,t,all ▸ g⟩

assert_kernel_only select
end
end TetraStereo.Clar.Comparison
