import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackMonotone

/-! # Sharp sign-pair testing bounds from a comparison on the branches -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {r : Bool}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

theorem Layout.compressed_variation
    (e : Garble (pathTable L (l.branch false)) (pathTable L (l.branch true))
      (fun c : Fin n → Bool => Hidden.trials r false c) (fun c => Hidden.trials r true c)) :
    variation (pathTable L (l.cat false)) (pathTable L (l.cat true)) ≤
      Hidden.rate (paletteMode r)^n := by
  have h := e.root (fun _ => Complex.normSq_nonneg _) (fun _ => Complex.normSq_nonneg _)
  rw [trials_affinity] at h
  apply le_trans _ h
  simp only [variation,pathTable,Hidden.affinity,table,Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  refine sum_le_sum fun z _ => ?_
  simpa only [table,Complex.normSq_eq_norm_sq] using (l.bound (F := L z) z)

theorem Layout.compressed_loss
    (e : Garble (pathTable L (l.branch false)) (pathTable L (l.branch true))
      (fun c : Fin n → Bool => Hidden.trials r false c) (fun c => Hidden.trials r true c)) :
    rootLoss (pathTable L (l.cat false)) (pathTable L (l.cat true)) ≤
      2 * branchMass r n := by
  apply le_trans _ (mul_le_mul_of_nonneg_left e.common (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [pathTable,table,l.interference,phase,Bool.false_eq_true,if_false,if_true,
    one_mul,neg_mul,←sub_eq_add_neg]
  exact pair_upper _ _

assert_kernel_only Layout.compressed_variation
assert_kernel_only Layout.compressed_loss

end
end TetraStereo.Clar.Hidden
