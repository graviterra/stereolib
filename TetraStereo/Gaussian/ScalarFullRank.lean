import TetraStereo.Gaussian.ScalarGraph
import TetraStereo.Gaussian.ScalarMetric

/-!
# Graviterra — full normalized distance and the resolvent

From trivial intersection with a total graph we recover rank one of
the image of the difference, bijectivity, and graph distance two.
No choice of an ambient matrix representative is required.
-/

noncomputable section
namespace Graviterra.ScalarTable
open Function Set ScalarMeets ScalarTerms
variable {V : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {X : V →+ V} {Y : V → V} (T : Ranks H)

lemma graph_sub (h : H.alg.has (ScalarTerms.graph Y)) (x y : V) :
    Y (x - y) = Y x - Y y :=
  H.diff h (x := ScalarLift.pair x (Y x)) (y := ScalarLift.pair y (Y y)) rfl rfl

include T in
theorem graph_rank (h : H.alg.has (ScalarTerms.graph Y)) :
    S.G.d (ScalarTerms.graph Y) = 1 := by
  have he : first V '' ScalarTerms.graph Y = univ := by
    apply eq_univ_of_forall
    intro u
    exact ⟨ScalarLift.pair (u ()) (Y (u ())),rfl,rfl⟩
  have hh := nullity T (select_has H.alg (fun _ : Unit => false)) h
  change S.G.d (ScalarTerms.graph Y) = S.G.d (first V '' ScalarTerms.graph Y) +
    S.G.d (part (first V) (ScalarTerms.graph Y)) at hh
  simpa only [he,part_first h (graph_vertical h),T.empty,add_zero,T.whole,
    Fintype.card_unit,Nat.cast_one] using hh

structure Gap (S : Space V κ) (Y X : V → V) : Prop where
  disjoint : ScalarTerms.graph Y ∩ ScalarTerms.graph X = {0}
  invertible : Bijective (fun x => Y x - X x)
  image : S.G.r (range (fun x => Y x - X x)) = 1
  distance : ScalarTable.dist S (ScalarTerms.graph Y) (ScalarTerms.graph X) = 2
include T in
theorem full_gap (hy : H.alg.has (ScalarTerms.graph Y)) (hx : H.alg.has (ScalarTerms.graph X))
    (e : ScalarTerms.graph Y ∩ ScalarTerms.graph X = {0}) : Gap S Y X := by
  have hg : H.alg.has (plot (slope X)) :=
    minus_has T (select_has H.alg (fun _ : Unit => true)) (map_has hx (fun _ => false))
  have ht : slope X '' ScalarTerms.graph Y = univ := by
    have h := nullity T hg hy
    rw [graph_rank T hy,slope_agreement,e,T.empty,add_zero] at h
    by_contra ne
    have hs := T.strict (image_has hg hy) H.alg.full (subset_univ _) ne
    rw [T.whole,Fintype.card_unit,Nat.cast_one] at hs
    exact hs.ne h.symm
  have onto : Surjective (fun x => Y x - X x) := by
    intro y
    obtain ⟨u,hu,h⟩ := ht.symm.subset (mem_univ (fun _ : Unit => y))
    refine ⟨u false,?_⟩
    change Y (u false) - X (u false) = y
    rw [show Y (u false) = u true from hu]
    exact congrFun h ()
  refine ⟨e,⟨?_,onto⟩,?_,?_⟩
  · intro x y h
    have same : X (x-y) = Y (x-y) := by
      rw [map_sub,graph_sub hy]
      symm
      apply sub_eq_zero.mp
      rw [sub_sub_sub_comm,show Y x - X x = Y y - X y from h,sub_self]
    have z : ScalarLift.pair (x-y) (Y (x-y)) ∈ ScalarTerms.graph Y ∩ ScalarTerms.graph X :=
      ⟨rfl,same⟩
    rw [e,mem_singleton_iff] at z
    exact sub_eq_zero.mp (congrFun z false)
  · rw [onto.range_eq]
    have a := T.one (H.alg.full (I := Unit))
    rw [T.whole,Fintype.card_unit,Nat.cast_one] at a
    exact a.symm
  unfold ScalarTable.dist
  rw [e,T.empty,graph_rank T hy,graph_rank T hx]
  norm_num

#print axioms graph_sub
#print axioms graph_rank
#print axioms full_gap

end Graviterra.ScalarTable
end
