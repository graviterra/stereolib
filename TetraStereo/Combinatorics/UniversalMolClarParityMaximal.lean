import TetraStereo.Combinatorics.UniversalMolClarParityJacobian

/-! # Detecting points of maximal rank analytically

At a point of maximal rank choose the chart from the local proof.
Its determinant equals one there. Wherever it is nonzero, the
rank of the original derivative is still maximal.
-/
namespace TetraStereo.Clar.Parity
open Module
open scoped Classical ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem rank_transfer {L M T : E →L[ℝ] E} (p : Function.Injective T)
    (k : ∀ v, M v = 0 → L (T v) = 0) : dimOut L ≤ dimOut M := by
  let K := L.toLinearMap.comp T.toLinearMap
  have t : Function.Surjective T.toLinearMap := LinearMap.surjective_of_injective p
  have a : L.toLinearMap.range ≤ K.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := t x
    exact ⟨y,congrArg L e⟩
  have b : M.toLinearMap.ker ≤ K.ker := fun v h => k v h
  have u := Submodule.finrank_mono b
  have v := K.finrank_range_add_finrank_ker
  have w := M.toLinearMap.finrank_range_add_finrank_ker
  unfold dimOut
  exact (Submodule.finrank_mono a).trans (by omega)

theorem rank_chart {L M B : E →L[ℝ] E} {F : E → E} {x : E}
    (d : HasFDerivAt F M x) (b : ∀ z, L (B (L z)) = L z)
    (p : Function.Injective (fderiv ℝ (fun z => z + B (F z - L z)) x)) :
    dimOut L ≤ dimOut M := by
  apply rank_transfer p
  intro v e
  have D := (hasFDerivAt_id (𝕜 := ℝ) x).add
    (B.hasFDerivAt.comp x (d.sub L.hasFDerivAt))
  have u : fderiv ℝ (fun z => z + B (F z - L z)) x v = v + B (M v - L v) :=
    DFunLike.congr_fun D.fderiv v
  rw [u,e,zero_sub,map_neg,map_add,map_neg,b,add_neg_cancel]

theorem maximal_function {ι : Type*} [Fintype ι] {F : Space ι → Space ι}
    (c : ContDiff ℝ ω F) :
    ∃ g : Space ι → ℝ, ContDiff ℝ ω g ∧ (∃ x, g x ≠ 0) ∧
      ∀ z, g z ≠ 0 → ∀ w, dimOut (fderiv ℝ F w) ≤ dimOut (fderiv ℝ F z) := by
  obtain ⟨x,_,top⟩ := maximal (F := F) Set.univ_nonempty
  let L := fderiv ℝ F x
  obtain ⟨B,b⟩ := generalized L
  let H (z) := z + B (F z - L z)
  have ch : ContDiff ℝ ω H := contDiff_id.add (B.contDiff.comp (c.sub L.contDiff))
  have d := c.differentiable (by simp)
  have k : HasFDerivAt H (ContinuousLinearMap.id ℝ _) x := by
    have e := (hasFDerivAt_id (𝕜 := ℝ) x).add
      (B.hasFDerivAt.comp x ((d x).hasFDerivAt.sub L.hasFDerivAt))
    simpa [H,Function.comp_def,L] using e
  refine ⟨jacobian H,jacobian_analytic ch,⟨x,by rw [jacobian_id k];exact one_ne_zero⟩,?_⟩
  intro z nz w
  exact (top w (Set.mem_univ _)).trans
    (rank_chart (d z).hasFDerivAt b (jacobian_injective nz))

assert_kernel_only maximal_function
end
end TetraStereo.Clar.Parity
