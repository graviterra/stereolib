import TetraStereo.Gaussian.ScalarColumnExact
import TetraStereo.Gaussian.ScalarLocalInverse

/-!
# Graviterra — realizing an arbitrary pencil on its reachable quotient

Saturate the input-output relation by Z on both sides. If every element
of Z is the residual of a witness with input in Z, then every solution
modulo Z can be corrected to an exact one. This is the step that retains
the full quantitative information in a comparison with a generic action.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)} {Z : Set (J → Space S)}
  (i o : J → I)

def saturation (P : Set (I → Space S)) (Z : Set (J → Space S)) :=
  plus (select (Sum.elim i o) '' P) (rect Z Z)

theorem saturation_old [Module ℚ (Space S)] (l : WithLinear D ℚ) (hp : D.has P) (hz : D.has Z) :
    D.has (saturation i o P Z) :=
  ScalarMatrixRules.sum l (ScalarMatrixRules.map_image (select_has D _) hp)
    (D.cap (D.pull Sum.inl hz) (D.pull Sum.inr hz))

omit [Fintype I] in
theorem saturated_start (hz : (ambient S).alg.has Z) :
    start (saturation i o P Z) = plus (select i '' P) Z := by
  unfold start saturation
  rw [plus_image,image_image]
  have e : select Sum.inl '' rect Z Z = Z := by
    exact Subset.antisymm (image_subset_iff.mpr (fun _ h => h.1))
      (fun x hx => ⟨Sum.elim x 0,⟨hx,(ambient S).zero hz⟩,rfl⟩)
  rw [e]
  rfl

omit [Fintype I] in
theorem saturated_vertical (hz : (ambient S).alg.has Z)
    (det : ∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) :
    VerticalIn (saturation i o P Z) Z := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩ e
  have input : select i x ∈ Z := by
    have h : select i x + y ∘ Sum.inl = 0 := e
    have h' : select i x + y ∘ Sum.inl ∈ Z := h.symm ▸ (ambient S).zero hz
    simpa only [add_sub_cancel_right] using (ambient S).diff hz h' hy.1
  show select o x + y ∘ Sum.inr ∈ Z
  simpa only [zero_sub,sub_neg_eq_add] using (ambient S).diff hz
    (det x hx input) ((ambient S).diff hz ((ambient S).zero hz) hy.2)

theorem saturated_agreement (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Z)
    (stable : ∀ x ∈ Z, X ∘ x ∈ Z)
    (onto : residual i o X '' restrictInput P i Z = Z) :
    agreement (saturation i o P Z) X =
      plus (select i '' part (residual i o X) P) Z := by
  apply Subset.antisymm
  · rintro x ⟨_,⟨⟨_,⟨u,hu,rfl⟩,w,hw,rfl⟩,eq⟩,rfl⟩
    have h : residual i o X u = X ∘ (w ∘ Sum.inl) - w ∘ Sum.inr := by
      funext j
      have a : u (o j) + w (.inr j) = X (u (i j) + w (.inl j)) :=
        (res_zero _ _ _ _).mp eq j
      rw [map_add] at a
      change u (o j) - X (u (i j)) = X (w (.inl j)) - w (.inr j)
      exact sub_eq_sub_iff_add_eq_add.mpr (a.trans (add_comm _ _))
    have hZ : residual i o X u ∈ Z := h.symm ▸ (ambient S).diff hz (stable _ hw.1) hw.2
    obtain ⟨v,hv,he⟩ := onto.symm.subset hZ
    have hzero : residual i o X (u-v) = 0 := by rw [map_sub,he,sub_self]
    have hin : select i v + w ∘ Sum.inl ∈ Z := by
      simpa only [zero_sub,sub_neg_eq_add] using (ambient S).diff hz hv.2
        ((ambient S).diff hz ((ambient S).zero hz) hw.1)
    refine ⟨_,⟨u-v,⟨(ambient S).diff hp hu hv.1,hzero⟩,rfl⟩,_,hin,?_⟩
    change select i (u-v) + (select i v + w ∘ Sum.inl) = select i u + w ∘ Sum.inl
    rw [map_sub,← add_assoc,sub_add_cancel]
  rintro _ ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩
  let f := select (V := Space S) (Sum.elim i o)
  let z := Sum.elim y (X ∘ y)
  have mem : f x + z ∈ saturation i o P Z :=
    ⟨_,⟨x,hx.1,rfl⟩,z,⟨hy,stable y hy⟩,rfl⟩
  refine ⟨_,⟨mem,(res_zero _ _ _ _).mpr ?_⟩,rfl⟩
  intro j
  change x (o j) + X (y j) = X (x (i j) + y j)
  rw [map_add,(res_zero _ _ _ _).mp hx.2 j]

#print axioms saturation_old
#print axioms saturated_start
#print axioms saturated_vertical
#print axioms saturated_agreement

end Graviterra.ScalarIteration
end
