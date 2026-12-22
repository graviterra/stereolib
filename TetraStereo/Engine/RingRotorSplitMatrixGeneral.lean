import TetraStereo.Engine.RingRotorSplitMatrixThin

/-! # Scalar shifts with no decay assumption and arbitrary zero rows -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


open Power
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {d s : ℕ → ℝ}
    (hj : P.κ = 1 → P.left ≠ P.right)
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
    (hd : ¬ Summable (fun n => cost P.κ (s n) (d n))) (hs : ∀ n, 0 ≤ s n)
include hj hx hi hm hd hs


theorem general (h₂ : ∀ n, MemLp (X n) 2 μ) {V : ℝ} (hv : ∀ n, variance (X n) μ ≤ V) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ n, d (i n) ≠ 0) ∧ Readable μ (X ∘ i) (d ∘ i) := by
  by_cases h : Summable (fun n => d n ^ 2)
  · obtain ⟨i,hmi,hw,h₀,hu⟩ := thin P.large.le hs h hd
    have ht : Tendsto d atTop (𝓝 0) := by
      have hh := h.tendsto_atTop_zero.sqrt
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [sqrt_sq_eq_abs,sqrt_zero,Real.norm_eq_abs] using hh
    exact ⟨i,hmi,h₀,P.readable (s := s ∘ i) hj (fun n => hx (i n))
      (hi.precomp (g := i) hmi.injective) (fun n => hm (i n)) h₀
      (fun n => hs (i n)) (ht.comp hmi.tendsto_atTop) hu hw⟩
  obtain ⟨i,hmi,hw,h₀⟩ := square_rows h
  exact ⟨i,hmi,h₀,linear (X := X ∘ i) (fun n => h₂ (i n))
    (hi.precomp (g := i) hmi.injective) (fun n => hv (i n)) h₀ hw⟩

theorem exact_read (h₂ : ∀ n, MemLp (X n) 2 μ) {V : ℝ} (hv : ∀ n, variance (X n) μ ≤ V) :
    ∃ D : (ℕ → ℝ) → ℝ, Measurable D ∧
      ∀ᵐ u ∂μ, ∀ t : ℝ, D (fun n => X n u + d n*t) = t := by
  obtain ⟨i,_,h₀,D,hmD,hD⟩ := P.general hj hx hi hm hd hs h₂ hv
  refine ⟨fun y => D (y ∘ i), hmD.comp (measurable_pi_lambda _ fun n => measurable_pi_apply (i n)),?_⟩
  filter_upwards [hD] with u hu t
  apply hu
  refine tendsto_const_nhds.congr fun n => ?_
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (h₀ n)]

assert_kernel_only general
assert_kernel_only exact_read
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
