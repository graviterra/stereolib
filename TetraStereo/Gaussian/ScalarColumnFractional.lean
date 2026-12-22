import TetraStereo.Gaussian.ScalarColumnFraction

/-!
# Graviterra — the exact fractional prediction threshold

A simultaneous prediction inequality for every old input and quotient
is equivalent to a single interpolated test at that length. The proof
uses the reachable subspace to remove the generic part of the column.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J] {t : ℝ} {P : Set (Index (n+1) J → Space S)}
  (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (ht : t ∈ Icc (0:ℝ) 1)
include hd hx ht

theorem mix (h : Density D X n) (h' : Density D X (n+1)) : Fractional D X n t := by
  intro J _ P hp
  have g : gain X (select prev '' P) ≤ 0 :=
    sub_nonpos.mpr (h (ScalarMatrixRules.map_image (select_has D prev) hp))
  have g' : gain X P ≤ 0 := sub_nonpos.mpr (h' hp)
  exact (profit_upper hx (hd hp) ht).trans ((blend_le ht g g').trans_eq (by simp [blend]))

include keep in
theorem fractional_suffices (h : Fractional D X n t) : Affordable D X ((n:ℝ)+1+t) := by
  intro J _ R Z hr hz det
  exact (predict_paths hd hr hz det hx keep ht n).trans (h (old hr _))

omit hd hx ht in
theorem includes_rect {I K : Type} [Fintype I] {Q : Set (I → Space S)}
    {Z : Set (K → Space S)} (i o : K → I) (hq : (ambient S).alg.has Q) :
    rect Z Z ⊆ saturation i o Q Z := by
  intro v hv
  exact ⟨_,⟨0,(ambient S).zero hq,rfl⟩,v,hv,by rw [AddMonoidHom.map_zero,zero_add]⟩

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
include cl l keep hu

theorem fractional_detects (hp : D.has P) :
    ∃ (T : Set ((Fin (n+1) × J) ⊕ (Fin (n+1) × J) → Space S)) (Z : Set (Fin (n+1) × J → Space S)),
      D.has T ∧ D.has Z ∧ VerticalIn T Z ∧ rect Z Z ⊆ T ∧
        profit X t P ≤ valueAt X ((n:ℝ)+1+t) T Z := by
  obtain ⟨Z,hz,hT,det,f⟩ := quotient_formula prev next hd l cl hu hp
  obtain ⟨_,e⟩ := f X hx keep
  refine ⟨_,_,hT,hz,det,includes_rect _ _ (hd hp),?_⟩
  have eq : list U (restrictInput P prev Z) = list U P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu.avoids hp hz prev next
      (of_vertical prev next (hd hz) det) v h.1 ?_⟩,h.2⟩⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have a : ∀ k, Density D U k := (all_iff hd cl l hu.graph hu.keep).mpr hu.avoids
  have d := mix hd hu.graph ht (a n) (a (n+1)) (restrict_has prev hp hz)
  rw [profit,eq] at d
  rw [valueAt,← e,saturated_start prev next (hd hz),rank_saturated prev (hd hp) (hd hz),
    ← fraction_charge (hd hp) (hd hz) t,profit]
  unfold list at *
  linarith only [d]

theorem fractional_iff : Fractional D X n t ↔ Affordable D X ((n:ℝ)+1+t) := by
  refine ⟨fractional_suffices hd hx keep ht,?_⟩
  intro h J _ P hp
  obtain ⟨_,_,hT,hz,det,_,e⟩ := fractional_detects hd hx keep ht cl l hu hp
  exact e.trans (h hT hz det)

#print axioms mix
#print axioms includes_rect
#print axioms fractional_suffices
#print axioms fractional_detects
#print axioms fractional_iff

end Graviterra.ScalarIteration
end
