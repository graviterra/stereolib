import TetraStereo.Gaussian.ScalarGeneric
import TetraStereo.Gaussian.ScalarArity

/-!
# Graviterra — a sharp rank-distance bound per use of the graph

A response with m operator equations changes rank by at most m times
the normalized rank of the difference. This holds for every arithmetic
domain, regardless of its number of output coordinates. If the first
graph itself can be tested, a single equation attains the bound.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarWitness
variable {V I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {X Y : V →+ V}

private def block (U : Set (Unit → V)) (J : Type) : Set (J → V) :=
  {v | ∀ j, (fun _ : Unit => v j) ∈ U}

private theorem block_has {U : Set (Unit → V)} (hu : H.alg.has U) (J : Type) [Fintype J] :
    H.alg.has (block U J) :=
  H.alg.all _ fun j : J => H.alg.pull (fun _ : Unit => j) hu

variable (T : Ranks H)
include T

private theorem block_rank {U : Set (Unit → V)} (hu : H.alg.has U) (J : Type) [Fintype J] :
    S.G.d (block U J) = (Fintype.card J : ℝ) * S.G.d U := by
  refine Fintype.induction_empty_option (P := fun J [_] =>
    S.G.d (block U J) = (Fintype.card J : ℝ) * S.G.d U) ?_ ?_ ?_ J
  · intro A B _ e ih
    letI := Fintype.ofEquiv B e.symm
    have eq : {v : A → V | v ∘ e.symm ∈ block U B} = block U A := by
      ext v
      exact ⟨fun h j => by simpa using h (e j), fun h j => h (e.symm j)⟩
    rw [reindex_rank T (block_has hu B) e.symm,eq,← Fintype.card_congr e]
    exact ih
  · have eq : block U PEmpty = {0} := by
      ext v
      exact iff_of_true (fun j => j.elim) (funext fun j => j.elim)
    change S.G.d (block U PEmpty) = (Fintype.card PEmpty.{1} : ℝ) * S.G.d U
    rw [eq,T.empty]
    simp
  intro A _ ih
  have drop : ScalarSyntax.drop (block U (Option A)) = block U A := by
    ext v
    constructor
    · rintro ⟨a,h⟩ j
      exact h (some j)
    intro h
    refine ⟨0,?_⟩
    rintro (_|j)
    · exact H.zero hu
    exact h j
  have fibre : vert (block U (Option A)) = read U := by
    ext v
    refine ⟨fun h => h none,?_⟩
    rintro h (_|j)
    · exact h
    exact H.zero hu
  rw [option_rank T (block_has hu _),drop,fibre,ih,← T.one hu,Fintype.card_option,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem difference_rank (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) :
    S.G.d (slope Y '' ScalarTerms.graph X) =
      ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2 := by
  have hs : H.alg.has (plot (slope Y)) :=
    minus_has T (select_has H.alg (fun _ : Unit => true)) (map_has hy (fun _ => false))
  have e := nullity T hs hx
  rw [graph_rank T hx,slope_agreement] at e
  unfold ScalarTable.dist
  rw [graph_rank T hx,graph_rank T hy]
  linarith only [e]

variable [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}

private theorem loss (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) (hp : H.alg.has P)
    (i o : J → I) (k : K → I) :
    score S P i o k X - score S P i o k Y ≤
      Fintype.card J * (ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2) := by
  let A := part (residual i o X) P
  let B := part (residual i o Y) P
  let R := part (residual i o Y) A
  let W := slope Y '' ScalarTerms.graph X
  have ry : H.alg.has (plot (residual i o Y)) := minus_has T (select_has H.alg o) (map_has hy i)
  have ha : H.alg.has A := part_has (minus_has T (select_has H.alg o) (map_has hx i)) hp
  have hb : H.alg.has B := part_has ry hp
  have hr : H.alg.has R := part_has ry ha
  have hw : H.alg.has W := image_has
    (minus_has T (select_has H.alg (fun _ : Unit => true)) (map_has hy (fun _ => false))) hx
  have sub : residual i o Y '' A ⊆ block W J := by
    rintro _ ⟨v,hv,rfl⟩ j
    exact ⟨ScalarLift.pair (v (i j)) (v (o j)),((res_zero ..).mp hv.2 j).symm,rfl⟩
  have cost := ScalarTable.mono T (image_has ry ha) (block_has hw J) sub
  rw [block_rank T hw] at cost
  have hk := select_has H.alg k
  have e₁ := nullity T hk ha
  have e₂ := nullity T hk hr
  have e₃ := nullity T ry ha
  have d := ScalarTable.mono T (part_has hk hr) (part_has hk ha) (fun _ hu => ⟨hu.1.1,hu.2⟩)
  have bound := ScalarTable.mono T (image_has hk hr) (image_has hk hb)
    (Set.image_mono (fun _ hu => ⟨hu.1.1,hu.2⟩ : R ⊆ B))
  rw [← difference_rank T hx hy]
  change S.G.d (select k '' A) - S.G.d (select k '' B) ≤ Fintype.card J * S.G.d W
  change S.G.d A = S.G.d (residual i o Y '' A) + S.G.d R at e₃
  linarith only [cost,e₁,e₂,e₃,d,bound]

theorem equation_error (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) (hp : H.alg.has P)
    (i o : J → I) (k : K → I) :
    |score S P i o k X - score S P i o k Y| ≤
      Fintype.card J * (ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2) := by
  refine abs_sub_le_iff.mpr ⟨loss T hx hy hp i o k,?_⟩
  rw [dist_symm]
  exact loss T hy hx hp i o k

theorem coincidence (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) :
    score S (ScalarTerms.graph X) (fun _ : Unit => false) (fun _ => true) (fun _ : Unit => false) Y =
      S.G.d (ScalarTerms.graph X ∩ ScalarTerms.graph Y) := by
  change S.G.d (first V '' part (slope Y) (ScalarTerms.graph X)) = _
  rw [slope_agreement]
  symm
  apply select_rank T (H.alg.cap hx hy) (fun _ : Unit => false)
  intro v hv h
  have a : v false = 0 := congrFun h ()
  exact funext fun b => by
    cases b
    · exact a
    exact graph_vertical hx v hv.1 a

theorem attained (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) :
    score S (ScalarTerms.graph X) (fun _ : Unit => false) (fun _ => true) (fun _ : Unit => false) X -
      score S (ScalarTerms.graph X) (fun _ : Unit => false) (fun _ => true) (fun _ : Unit => false) Y =
      ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2 := by
  rw [coincidence T hx hx,coincidence T hx hy,inter_self]
  unfold ScalarTable.dist
  rw [graph_rank T hx,graph_rank T hy]
  linarith only

#print axioms difference_rank
#print axioms equation_error
#print axioms coincidence
#print axioms attained

end Graviterra.ScalarSingle
end
