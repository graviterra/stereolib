import TetraStereo.Gaussian.ColumnCompanionInvariant

/-!
# Graviterra — a central graph expands to a graph on all copies

An old-invariant graph admits every input column by interpolation.
Its rank is exactly the number of input coordinates by the regular
rank law. The kernel is therefore zero and these coordinates are free.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function Module ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} {Q : Set (I × Bool → V)} [Fintype I] [Fintype J]

theorem free_of_rank (T : Ranks H) (hp : H.alg.has P) {s : Finset J}
    (onto : Onto P s) (eq : S.G.d P = (Fintype.card s : ℝ)) : Free P s := by
  let p := (Subtype.val : s → J)
  have im : select p '' P = univ := eq_univ_of_forall onto
  have n := nullity T (select_has H.alg p) hp
  rw [im,T.whole,eq] at n
  have hk := part_has (select_has H.alg p) hp
  have zero : part (select p) P = {0} := by
    by_contra ne
    have lt := T.strict (bot_has H.alg) hk (singleton_subset_iff.mpr (H.zero hk)) (Ne.symm ne)
    rw [T.empty] at lt
    linarith only [n,lt]
  refine ⟨onto,fun x hx hz => ?_⟩
  have h : x ∈ part (select p) P := ⟨hx,hz⟩
  rw [zero] at h
  exact h

def inputs (I : Type) [Fintype I] : Finset (I × Bool) :=
  Finset.univ.filter fun p => p.2 = false

theorem input_false (p : inputs I) : p.val.2 = false :=
  (Finset.mem_filter.mp p.property).2

def inputEquiv (I : Type) [Fintype I] : I ≃ inputs I where
  toFun i := ⟨(i,false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (input_false p).symm)

variable [Module ℚ V] {f : E →+* AddMonoid.End V} {B : Subfield E} {K : Subalgebra B E}
  {b : Basis I B K} {T : V →+ V} (C : Context H D f (entries b))
  (hs : Simple D) (cen : Center D f B)

include C hs cen in
theorem graph_free [Nontrivial V] (m : Match H D f (entries b) (ScalarTerms.graph T) Q)
    (inv : ColumnInvariant.Invariant D (ScalarTerms.graph T)) : Free Q (inputs I) := by
  refine free_of_rank C.ranks (C.inside m.large) ?_ ?_
  · intro y
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨U,hu,he⟩ := interpolate f (independent b) hx (y ∘ inputEquiv I)
    let v := ScalarLift.pair x (T x)
    refine ⟨_,m.stable C hs cen inv U hu _ (m.sends v rfl),?_⟩
    funext j
    obtain ⟨i,rfl⟩ := (inputEquiv I).surjective j
    exact he i
  rw [← m.rank,graph_rank C.ranks m.small,mul_one,Fintype.card_congr (inputEquiv I)]

#print axioms free_of_rank
#print axioms inputEquiv
#print axioms graph_free

end Graviterra.ColumnCompanion
end
