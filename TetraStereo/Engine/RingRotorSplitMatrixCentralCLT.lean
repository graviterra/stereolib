import TetraStereo.Engine.RingRotorSplitMatrixCentralProduct

/-! # Joint central limit theorem for any fixed number of adjacent increment blocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

open Launch (normal)
open Launch.FiniteShift (standard)
namespace WalkLaw

theorem normal_projection (m : ℕ) (c : Fin m → ℝ) :
    (∫ y, wave 1 (∑ i, c i * y i) ∂standard (Fin m)) =
      ∏ i, charFun normal (c i) := by
  simp_rw [wave_sum,wave_mul]
  rw [integral_fintype_prod_eq_prod (fun i => wave (c i))]
  simp_rw [charFun_apply_real]
  rfl

theorem block_dual (h : WalkLaw μ X K) (m : ℕ) (L : StrongDual ℝ (Fin m → ℝ)) :
    Tendsto (fun n => charFunDual (h.blockLaw m n : Measure (Fin m → ℝ)) L)
      atTop (𝓝 (charFunDual (standard (Fin m)) L)) := by
  let c := fun i => L (Pi.single i 1)
  have he (x : Fin m → ℝ) : Complex.exp ((L x : ℂ)*Complex.I) = wave 1 (∑ i, c i * x i) := by
    have hl : L x = ∑ i, c i * x i := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hh : Pi.single i (x i) = x i • (Pi.single i 1 : Fin m → ℝ) := by
        ext j
        by_cases h : j = i <;> simp [Pi.single_apply, h]
      rw [hh,map_smul,smul_eq_mul,mul_comm]
    simp [wave,hl]
  have hp (n : ℕ) : charFunDual (h.blockLaw m n : Measure (Fin m → ℝ)) L =
      ∏ i, charFun (μ.map (X 0)) (freq (c i) (variance (X 0) μ) n) ^ n := by
    rw [charFunDual_apply]
    change (∫ x, Complex.exp ((L x : ℂ)*Complex.I)
      ∂μ.map (blocks X (variance (X 0) μ) m n)) = _
    rw [integral_map (h.blocks_meas ..).aemeasurable (by fun_prop)]
    simp_rw [he]
    exact h.product m n c
  simp_rw [hp,charFunDual_apply,he,normal_projection]
  exact tendsto_finset_prod _ fun i _ => h.characteristic (c i)

theorem block_clt (h : WalkLaw μ X K) (m : ℕ) :
    Tendsto (fun n => h.blockLaw m n) atTop
      (𝓝 (⟨standard (Fin m), inferInstance⟩ : ProbabilityMeasure (Fin m → ℝ))) := by
  refine tendsto_of_subseq_tendsto fun f hf => ?_
  obtain ⟨R,_,g,hg,ht⟩ := (h.block_compact m).isSeqCompact
    (fun n => subset_closure (mem_range_self (f := h.blockLaw m) (f n)))
  have he : (R : Measure (Fin m → ℝ)) = standard (Fin m) := by
    apply Measure.ext_of_charFunDual
    funext L
    exact tendsto_nhds_unique
      ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
        (BoundedContinuousFunction.probCharDual L)) ((h.block_dual m L).comp (hf.comp hg.tendsto_atTop))
  have hr : R = ⟨standard (Fin m), inferInstance⟩ := Subtype.ext he
  exact ⟨g,hr ▸ ht⟩

assert_kernel_only block_dual
assert_kernel_only block_clt
end WalkLaw
end TetraStereo.Engine.RingSaddle.Width
