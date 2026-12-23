import TetraStereo.Engine.RingRotorSplitBiasNewFGrid

/-! # Integrating the tournament score at a neighboring grid point -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable [IsProbabilityMeasure P.law]

theorem score_int (s b : ι → ℝ) (ρ : ℝ) (I : Finset ℤ) (i : ℤ) (t : ℝ) :
    Integrable (P.scoreSum s b ρ I i) (P.panel s b t) := by
  unfold scoreSum
  apply integrable_finset_sum
  intro j _
  exact (P.stat_int s (along b (i*ρ)) (along b (j*ρ)) (along b t)).const_mul _

theorem score_estimate {s b : ι → ℝ} {ρ c C t : ℝ} {I : Finset ℤ} {i : ℤ}
    (hρ : 0 < ρ) (hc : 0 < c)
    (h₁ : P.deficitSum s (along b (i*ρ)) (along b t) ≤ C)
    (h₂ : ∀ j ∈ I, c*|((i-j:ℤ):ℝ)|^P.κ ≤
      P.deficitSum s (along b (i*ρ)) (along b (j*ρ))/256) :
    (∫ x, P.scoreSum s b ρ I i x ∂P.panel s b t) ≤
      ρ * ∑' j, P.charge C c j := by
  unfold scoreSum
  have hin (j : ℤ) (_ : j ∈ I) : Integrable (fun x => |(i:ℝ)*ρ-j*ρ| * exp (P.opinion s b ρ i j x)) (P.panel s b t) :=
    (P.stat_int s (along b (i*ρ)) (along b (j*ρ)) (along b t)).const_mul _
  rw [integral_finset_sum _ hin]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.charge_uniform C hc I i) hρ.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [integral_const_mul,charge,← mul_assoc,← sub_mul,abs_mul,abs_of_pos hρ,
    Int.cast_sub,mul_comm ρ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (P.stat_average s (along b (i*ρ)) (along b (j*ρ)) (along b t)).trans
  apply exp_le_exp.mpr
  simpa only [Int.cast_sub] using sub_le_sub h₁ (h₂ j hj)

theorem nearby_risk {s b : ι → ℝ} {ρ c C t : ℝ} {I : Finset ℤ} {i : ℤ}
    {g : (ι → ℝ) → ℝ}
    (hg : ∀ x, |g x-i*ρ| ≤ P.scoreSum s b ρ I i x)
    (ht : |i*ρ-t| ≤ ρ) (hρ : 0 < ρ) (hc : 0 < c)
    (h₁ : P.deficitSum s (along b (i*ρ)) (along b t) ≤ C)
    (h₂ : ∀ j ∈ I, c*|((i-j:ℤ):ℝ)|^P.κ ≤
      P.deficitSum s (along b (i*ρ)) (along b (j*ρ))/256) :
    P.absRisk s b t g ≤ ENNReal.ofReal (((∑' j, P.charge C c j)+1)*ρ) := by
  let f := fun x => P.scoreSum s b ρ I i x + ρ
  have hn (x) : 0 ≤ f x :=
    add_nonneg ((abs_nonneg _).trans (hg x)) hρ.le
  have hf : Integrable f (P.panel s b t) :=
    (P.score_int _ _ _ _ _ _).add (integrable_const _)
  have hm : P.absRisk s b t g ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂P.panel s b t :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      ((abs_sub_le _ _ _).trans (add_le_add (hg x) ht))
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn)] at hm
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [integral_add (P.score_int _ _ _ _ _ _) (integrable_const _),integral_const,
    probReal_univ,one_smul]
  linarith [P.score_estimate hρ hc h₁ h₂]

assert_kernel_only score_estimate
assert_kernel_only nearby_risk
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
