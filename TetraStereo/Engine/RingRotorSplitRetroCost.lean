import TetraStereo.Engine.RingRotorSplitRetroFatou

/-! # One-sided path comparison plus convergence of expected costs -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}
variable {Ω' E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x : ℕ → Ω → E} {x' : Ω' → E} {G : ℕ → Set Ω}

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [Zero F]
    {z : ℕ → Ω → F} {z' : Ω' → F} {c : ℕ → Ω → ℝ} {c' : Ω' → ℝ}

structure CostLimit (μ : Measure Ω) (ν : Measure Ω')
    (x : ℕ → Ω → E) (x' : Ω' → E) (G : ℕ → Set Ω)
    (z : ℕ → Ω → F) (z' : Ω' → F) (c : ℕ → Ω → ℝ) (c' : Ω' → ℝ) : Prop where
  mz : ∀ n, AEMeasurable (z n) μ
  mz' : AEMeasurable z' ν
  mc : ∀ n, AEMeasurable (c n) μ
  ic : ∀ᶠ n in atTop, Integrable (c n) μ
  ic' : Integrable c' ν
  pos : ∀ n, 0 ≤ᵐ[μ] c n
  pos' : 0 ≤ᵐ[ν] c'
  mean : Tendsto (fun n => ∫ ω, c n ω ∂μ) atTop (𝓝 (∫ ω, c' ω ∂ν))
  compare : ∀ᵐ ω ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G (n i)) →
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω)) →
      ∀ ε > 0, ∀ᶠ i in atTop, dist (z (n i) (w i)) (z' ω) ≤ c (n i) (w i) - c' ω + ε

open scoped NNReal
variable {f : F → ℝ} {D : ℝ} {k : ℝ≥0}

theorem test_shift {Z : Ω → F} {C : Ω → ℝ} (hm : AEMeasurable Z μ) (hi : Integrable C μ)
    (hf : ∀ x y, dist (f x) (f y) ≤ D) (hk : LipschitzWith k f) :
    Integrable (fun ω => f (Z ω) + k*C ω + (D-f 0)) μ ∧
    (∫ ω, f (Z ω) + k*C ω + (D-f 0) ∂μ) =
      (∫ ω, f (Z ω) ∂μ) + k * (∫ ω, C ω ∂μ) + (D-f 0) := by
  have hj : Integrable (fun ω => f (Z ω)) μ := by
    apply Integrable.of_bound (hk.continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable
      (D+|f 0|)
    refine Eventually.of_forall fun ω => ?_
    rw [norm_eq_abs]
    simpa only [Real.dist_eq,sub_zero] using
      (dist_triangle (f (Z ω)) (f 0) 0).trans (add_le_add (hf _ _) le_rfl)
  have hd : Integrable (fun ω => f (Z ω) + k*C ω) μ := hj.add (hi.const_mul _)
  refine ⟨hd.add (integrable_const _),?_⟩
  rw [integral_add hd (integrable_const _),integral_add hj (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]

omit [MetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] in
theorem test_nonneg (y : F) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x y, dist (f x) (f y) ≤ D) (k : ℝ≥0) :
    0 ≤ f y + k*C + (D-f 0) := by
  have h := hf 0 y
  rw [Real.dist_eq] at h
  linarith only [(abs_le.mp h).2,show 0 ≤ (k:ℝ)*C by positivity]

theorem CostLimit.lower (H : CostLimit μ ν x x' G z z' c c') (W : WeakInput μ ν x x' G)
    (hf : ∀ x y, dist (f x) (f y) ≤ D) (hk : LipschitzWith k f)
    {b : ℝ} (hb : b < ∫ ω, f (z' ω) ∂ν) :
    ∀ᶠ n in atTop, b < ∫ ω, f (z n ω) ∂μ := by
  let Y n ω := f (z n ω) + k*c n ω + (D-f 0)
  let Y' ω := f (z' ω) + k*c' ω + (D-f 0)
  have my (n : ℕ) : AEMeasurable (Y n) μ :=
    ((hk.continuous.measurable.comp_aemeasurable (H.mz n)).add
      (aemeasurable_const.mul (H.mc n))).add_const _
  have iy : ∀ᶠ n in atTop, Integrable (Y n) μ :=
    H.ic.mono fun n hi => (test_shift (H.mz n) hi hf hk).1
  have hp (n : ℕ) : 0 ≤ᵐ[μ] Y n :=
    (H.pos n).mono fun ω hw => test_nonneg _ hw hf k
  have hp' : 0 ≤ᵐ[ν] Y' := H.pos'.mono fun ω hw => test_nonneg _ hw hf k
  have hc : ∀ᵐ ω ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G (n i)) →
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω)) →
      ∀ t < Y' ω, ∀ᶠ i in atTop, t < Y (n i) (w i) := by
    filter_upwards [H.compare] with ω ho
    intro n hn w hw ht t hu
    let ε := (Y' ω-t)/(k+1)
    have he : 0 < ε := div_pos (sub_pos.mpr hu) (by positivity)
    have he' := div_mul_cancel₀ (Y' ω-t) (show (k:ℝ)+1 ≠ 0 by positivity)
    change ε*(k+1) = _ at he'
    filter_upwards [ho n hn w hw ht ε he] with i hi
    have h := (hk.dist_le_mul (z (n i) (w i)) (z' ω)).trans
      (mul_le_mul_of_nonneg_left hi k.coe_nonneg)
    rw [Real.dist_eq] at h
    unfold Y' at he'
    unfold Y
    linarith only [(abs_le.mp h).1,he',he]
  obtain ⟨b',hb',hb''⟩ := exists_between hb
  obtain ⟨ih,eh⟩ := test_shift H.mz' H.ic' hf hk
  have hb1 : b' + k * (∫ ω, c' ω ∂ν) + (D-f 0) < ∫ ω, Y' ω ∂ν := by
    unfold Y'
    rw [eh]
    linarith
  have ht := (H.mean.const_mul (k:ℝ)).eventually
    (gt_mem_nhds (show (k:ℝ)*(∫ ω, c' ω ∂ν) < k*(∫ ω, c' ω ∂ν)+(b'-b) by linarith))
  filter_upwards [W.lower my iy ih hp hp' hc hb1,H.ic,ht] with n hy hi ht'
  unfold Y at hy
  rw [(test_shift (H.mz n) hi hf hk).2] at hy
  linarith only [hy,ht']

assert_kernel_only CostLimit.lower

end TetraStereo.Engine.RingSaddle.Depth
