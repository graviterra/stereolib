import TetraStereo.Combinatorics.UniversalRingNetworkLeaf
import TetraStereo.Combinatorics.UniversalRingNetworkDecide

/-!
# A necessary degree condition for strict gains from joint readings

A single pendant atom, including an explicit terminal hydrogen,
suffices to identify every admissible central group by ordinary
readings. Extra restrictions are harmless if they retain a whole
neighbourhood relative to the exact bond constraints at this placement.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set Recover Flex

variable {I : Type} [Fintype I] {bond : I → I → Prop} {p : I → V}
  {i j : I} {U : Set (I → V)} {X : Set (Table I)}

theorem Leaf.identifies (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) (hu : U ∈ 𝓝 p) (sub : available bond p U ⊆ X) :
    OrdinaryIdentifies bond p X := by
  obtain ⟨W,w,op,inside⟩ := mem_nhds_iff.mp hu
  obtain ⟨q,qw,_,lock,inj,_,sol⟩ := (h.reconstruction n hp op inside).exists
  have inc : available bond p W ⊆ X := by
    rintro _ ⟨r,⟨rw,l,k⟩,rfl⟩
    exact sub ⟨r,⟨w rw,l,k⟩,rfl⟩
  have e : table q ∈ X := inc ⟨q,⟨qw,lock,inj⟩,rfl⟩
  intro m m' hm hm' same
  have eq : cluster (orbit m) (available bond p W) (table p) (table q) =
      cluster (orbit m') (available bond p W) (table p) (table q) := by
    ext F
    exact and_congr_right fun _ => and_congr_right fun f => same _ e _ (inc f)
  apply SetLike.coe_injective
  rw [← sol m hm _ _ (orbit_faithful m),← sol m' hm' _ _ (orbit_faithful m'),eq]

/-- No graph with a leaf or isolated site passes this necessary test.
The number of neighbours counts sites, irrespective of bond direction. -/
theorem two_neighbours (n : 4 ≤ Fintype.card I) (hp : Function.Injective p)
    (irr : ∀ i, ¬ bond i i) (hu : U ∈ 𝓝 p) (sub : available bond p U ⊆ X)
    (fails : ¬ OrdinaryIdentifies bond p X) (i : I) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (bond i j ∨ bond j i) ∧ (bond i k ∨ bond k i) := by
  have two (j : I) (ij : i ≠ j) : ∃ k, (bond i k ∨ bond k i) ∧ k ≠ j := by
    by_contra! no
    have h : Leaf bond i j := ⟨ij,no⟩
    exact fails (h.identifies n hp hu sub)
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,ne⟩ := exists_ne i
  obtain ⟨j,hj,_⟩ := two x ne.symm
  have off (y : I) (hy : bond i y ∨ bond y i) : i ≠ y := by
    rintro rfl
    exact irr i (hy.elim id id)
  obtain ⟨k,hk,nk⟩ := two j (off j hj)
  exact ⟨j,k,off j hj,off k hk,nk.symm,hj,hk⟩

assert_kernel_only Leaf.identifies
assert_kernel_only two_neighbours

end TetraStereo.Combinatorics.RingBoundary.Network
