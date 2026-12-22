import TetraStereo.Gaussian.ScalarLocalTest
import TetraStereo.Gaussian.ScalarCoefficients

/-!
# Graviterra — a locally predictable unit has predictable inverse

The two projections of the old orbit of (v,Xv) have identical images.
Rank-nullity then gives equal ranks to the two preimages of an old Z.
Their inclusion is consequently reversible.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable ScalarChain Reconstruction
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {X Y : Space S →+ Space S} {P : Set (I → Space S)}

theorem restricted_rank (i : J → I) (hp : (ambient S).alg.has P)
    (hz : (ambient S).alg.has Z) :
    rank (restrictInput P i Z) =
      rank ((select i '' P) ∩ Z) + (rank P - rank (select i '' P)) := by
  have hn := nullity (ranks S) (select_has (ambient S).alg i) (restrict_has i hp hz)
  have he : select i '' restrictInput P i Z = select i '' P ∩ Z := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hz'⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hz'⟩
    rintro ⟨⟨x,hx,rfl⟩,hz'⟩
    exact ⟨x,⟨hx,hz'⟩,rfl⟩
  have hk : part (select i) (restrictInput P i Z) = part (select i) P := by
    ext x
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    exact (show select i x ∈ Z by rw [h.2]; exact (ambient S).zero hz)
  rw [he,hk] at hn
  exact hn.trans (congrArg (_ + ·) (eq_sub_of_add_eq' (nullity (ranks S)
    (select_has (ambient S).alg i) hp).symm))

theorem reversible (i o : J → I) (hp : (ambient S).alg.has P)
    (hz : (ambient S).alg.has Z) (he : select i '' P = select o '' P)
    (inc : restrictInput P i Z ⊆ restrictInput P o Z) :
    restrictInput P o Z ⊆ restrictInput P i Z := by
  have heq : rank (restrictInput P i Z) = rank (restrictInput P o Z) := by
    rw [restricted_rank i hp hz,restricted_rank o hp hz,he]
  by_contra hn
  exact ((ranks S).strict (restrict_has i hp hz) (restrict_has o hp hz) inc
    (fun e => hn e.symm.subset)).ne heq

variable [Module ℚ (Space S)]

theorem comp_keeps {T : Module.End ℚ (Space S)} (ht : EndPreserves D T)
    (hy : Preserves D Y) : EndPreserves D (T.comp (asLinear Y)) :=
  fun {_} [_] {_} hp x hx => ht hp _ (hy hp x hx)

omit [Fintype J] in
theorem both_images (hx : Preserves D X) (hy : Preserves D Y) (e : LeftInverse Y X) :
    select Sum.inl '' relation D v X = select Sum.inr '' relation D v X := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨T,ht,rfl⟩,rfl⟩
    refine ⟨_,⟨_,comp_keeps ht hy,rfl⟩,funext fun j => ?_⟩
    exact congrArg T (e (v j))
  rintro _ ⟨_,⟨T,ht,rfl⟩,rfl⟩
  exact ⟨_,⟨_,comp_keeps ht hx,rfl⟩,rfl⟩

theorem Predicts.inverse (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hz : D.has Z)
    (hx : Preserves D X) (hy : Preserves D Y) (e : LeftInverse Y X)
    (h : Predicts D Z v X) : Predicts D Z v Y := by
  intro T ht hv
  let F := T.comp (asLinear Y)
  have hh : EndPreserves D F := comp_keeps ht hy
  have he : F ∘ (X ∘ v) = T ∘ v := funext fun j => congrArg T (e (v j))
  have he' := reversible Sum.inl Sum.inr (hd (relation_old hd l cl v X)) (hd hz)
    (both_images hx hy e) h.deterministic
  have hh' : F ∘ (X ∘ v) ∈ Z := he.symm ▸ hv
  exact (he' ⟨⟨F,hh,rfl⟩,hh'⟩).2

#print axioms restricted_rank
#print axioms reversible
#print axioms both_images
#print axioms Predicts.inverse

end Graviterra.ScalarLocal
end
