import TetraStereo.Engine.RingRotorSplitMatrixAnchorPanel

/-! # Entrywise covariance convergence suffices for a finite panel -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
open Launch.FiniteShift (standard)
variable {ι : Type} [Fintype ι]

variable {κ : Type} [Fintype κ]

theorem convergence {P : ℕ → ProbabilityMeasure (ι → ℝ)} {Q : ProbabilityMeasure (ι → ℝ)}
    {K : ℕ → ι → ι → ℝ} {H : ι → ι → ℝ}
    (hp : ∀ n, Gaussian (P n) (K n)) (hq : Gaussian Q H)
    (hd : ∀ n i, K n i i = 1) (hk : ∀ j k, Tendsto (fun n => K n j k) atTop (𝓝 (H j k))) :
    Tendsto P atTop (𝓝 Q) := by
  classical
  refine weak P Q (fun n => marginal (hp n) (hd n)) fun L => ?_
  let c := fun i => L (Pi.single i 1)
  have he : (L : (ι → ℝ) → ℝ) = linear c := by
    funext x
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      by_cases h : j = i <;> simp [Pi.single_apply, h]
    rw [hh,map_smul,smul_eq_mul,mul_comm]
  have h' (n : ℕ) : (P n : Measure (ι → ℝ)).map (linear c) =
      gaussianReal 0 (∑ j, ∑ k, c j*c k*K n j k).toNNReal := hp n c
  simp_rw [charFunDual_eq_charFun_map_one,he,h',hq c]
  have hc : Continuous (fun x : ℝ => charFun (gaussianReal 0 x.toNNReal) 1) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  exact hc.continuousAt.tendsto.comp (tendsto_finset_sum _ fun j _ =>
    tendsto_finset_sum _ fun k _ => (hk j k).const_mul _)

theorem independent {P : ℕ → ProbabilityMeasure (ι → ℝ)} {K : ℕ → ι → ι → ℝ}
    (hp : ∀ n, Gaussian (P n) (K n)) (hd : ∀ n i, K n i i = 1)
    (hk : ∀ j k, j ≠ k → Tendsto (fun n => K n j k) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (⟨standard ι, inferInstance⟩ : ProbabilityMeasure (ι → ℝ))) := by
  classical
  have he : labels (id : ι → ι) = ⟨standard ι, inferInstance⟩ := Subtype.ext Measure.map_id
  rw [← he]
  refine convergence hp (labels_gaussian id) hd ?_
  intro j k
  by_cases h : j = k
  · simp [delta,h,hd]
  · simpa [delta,h] using hk j k h

assert_kernel_only convergence
assert_kernel_only independent
end TetraStereo.Engine.RingSaddle.Vary.Anchor
