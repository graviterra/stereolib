import TetraStereo.Combinatorics.UniversalMolClarFlips

/-! # A triangular region supports at most two completions

An alternative drawing must move at least three right sites.
At a fixed three-site support three distinct completions would
force a four-cycle in the honeycomb.
-/
namespace TetraStereo.Clar.Hex
open Finset Equiv Matching
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {a : Chart E} {P Q T : Drawing E}

theorem square_free (a : Chart E) {i j l k : I}
    (e : E i l) (f : E i k) (g : E j l) (h : E j k) (n : l ≠ k) : i = j :=
  a.ri (no_square (a.near _ _ e) (a.near _ _ f) (a.near _ _ g) (a.near _ _ h) (a.li.ne n))

theorem triple_change (a : Chart E) (n : P ≠ Q) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      P.val i ≠ Q.val i ∧ P.val j ≠ Q.val j ∧ P.val k ≠ Q.val k := by
  obtain ⟨i,hi⟩ : ∃ i, P.val i ≠ Q.val i := by
    by_contra! e;exact n (Subtype.ext (Equiv.ext e))
  let j := P.val.symm (Q.val i)
  let k := P.val.symm (Q.val j)
  have pj : P.val j = Q.val i := P.val.apply_symm_apply _
  have pk : P.val k = Q.val j := P.val.apply_symm_apply _
  have ij : i ≠ j := fun e => hi ((congrArg P.val e).trans pj)
  have hj : P.val j ≠ Q.val j := fun e => ij (Q.val.injective (pj.symm.trans e))
  have jk : j ≠ k := fun e => hj ((congrArg P.val e).trans pk)
  have hk : P.val k ≠ Q.val k := fun e => jk (Q.val.injective (pk.symm.trans e))
  refine ⟨i,j,k,ij,?_,jk,hi,hj,hk⟩
  intro e
  exact ij (square_free a (P.property i) (Q.property i)
    (by rw [e,pk];exact Q.property j) (by rw [← pj];exact P.property j) hi)

def Off (S : Finset I) (P Q : Drawing E) := ∀ i, i ∉ S → P.val i = Q.val i

theorem all_moved (a : Chart E) {S : Finset I} (small : S.card ≤ 3)
    (off : Off S P Q) (ne : P ≠ Q) : ∀ i ∈ S, P.val i ≠ Q.val i := by
  obtain ⟨i,j,k,ij,ik,jk,ni,nj,nk⟩ := triple_change a ne
  have e (r) (h : P.val r ≠ Q.val r) : r ∈ S := by_contra fun n => h (off r n)
  have sub : ({i,j,k} : Finset I) ⊆ S := by simp [insert_subset_iff,singleton_subset_iff,e _ ni,e _ nj,e _ nk]
  have eq := eq_of_subset_of_card_le sub (by simpa [ij,ik,jk] using small)
  rw [← eq]
  simp [ni,nj,nk]

theorem stable_off {S : Finset I} (off : Off S P Q) (i : I) :
    P.val.symm (Q.val i) ∈ S ↔ i ∈ S := by
  constructor
  · intro h;by_contra n
    rw [← off i n,P.val.symm_apply_apply] at h
    exact n h
  · intro h
    by_contra n
    have e := off _ n
    rw [P.val.apply_symm_apply] at e
    exact n ((Q.val.injective e) ▸ h)

theorem two_only (a : Chart E) {S : Finset I} (small : S.card ≤ 3)
    (off : Off S P Q) (n : P ≠ Q) (other : Off S P T) : T = P ∨ T = Q := by
  by_contra! bad
  have qt : Off S Q T := fun i h => (off i h).symm.trans (other i h)
  have possible (i) (hi : i ∈ S) (k) (hk : k ∈ S) : E i (P.val k) := by
    have pq := all_moved a small off n i hi
    have pt := all_moved a small other (Ne.symm bad.1) i hi
    have st := all_moved a small qt (Ne.symm bad.2) i hi
    have inside {X : Drawing E} (h : Off S P X) : X.val i ∈ S.image P.val :=
      mem_image.mpr ⟨_,(stable_off h i).mpr hi,P.val.apply_symm_apply _⟩
    have sub : ({P.val i,Q.val i,T.val i} : Finset I) ⊆ S.image P.val := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image_of_mem _ hi,inside off,inside other⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ P.val.injective];simpa [pq,pt,st] using small)
    have m := mem_image_of_mem P.val hk
    rw [← eq] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with e|e|e
    · rw [e];exact P.property i
    · rw [e];exact Q.property i
    · rw [e];exact T.property i
  obtain ⟨i,j,k,ij,_,_,ni,nj,_⟩ := triple_change a n
  have hi : i ∈ S := by_contra fun g => ni (off _ g)
  have hj : j ∈ S := by_contra fun g => nj (off _ g)
  exact ij (square_free a (possible i hi i hi) (possible i hi j hj) (possible j hj i hi)
    (possible j hj j hj) (P.val.injective.ne ij))

variable [Fintype I]
def triangle (a : Chart E) (p : Point) := univ.filter fun i => Triangle p (a.R i)

theorem triangle_small (a : Chart E) (p : Point) : (triangle a p).card ≤ 3 := by
  have sub : (triangle a p).image a.R ⊆ {p,east p,north p} := by
    intro r h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have e := (mem_filter.mp hi).2
    simp only [Triangle] at e
    simp only [mem_insert,mem_singleton,Prod.ext_iff,east,north]
    omega
  rw [← card_image_of_injective _ a.ri]
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right card_le_two 1))

assert_kernel_only triple_change
assert_kernel_only two_only
assert_kernel_only triangle_small
end
end TetraStereo.Clar.Hex
