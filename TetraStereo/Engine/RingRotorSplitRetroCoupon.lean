import TetraStereo.Engine.RingRotorSplitRetroCubic

/-! # Expected increments of the drawdown potential over active prefixes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

def panel (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (A : Set Ω) (ω : Ω) :=
  A.indicator (fun y => coupon r (draw X n y) (X n y)) ω

variable [IsProbabilityMeasure μ]

theorem Online.panel_mean (H : Online μ ℱ X K v) {A : Set Ω} {n : ℕ}
    (ha : MeasurableSet[ℱ n] A) (hr : 0 < r) (hs : ∀ ω ∈ A, span X n ω < r) :
    Integrable (panel X r n A) μ ∧
    (∫ ω, panel X r n A ω ∂μ) = v*(3*(∫ ω in A, draw X n ω ∂μ)-r*μ.real A) := by
  have hm := ℱ.le n _ ha
  let Y := fun ω => 2*r*draw X n ω - 3*(draw X n ω)^2
  let Z := fun ω => 3*draw X n ω-r
  have hy : Measurable[ℱ n] Y := (measurable_const.mul (H.draw_seen _)).sub
    (measurable_const.mul ((H.draw_seen _).pow_const _))
  have hz : Measurable[ℱ n] Z := (measurable_const.mul (H.draw_seen _)).sub measurable_const
  have hd : IntegrableOn (draw X n) A μ := by
    refine Integrable.of_bound ((H.draw_seen n).mono (ℱ.le _) le_rfl).aestronglyMeasurable r ?_
    filter_upwards [ae_restrict_mem hm] with ω hw
    rw [norm_eq_abs,abs_of_nonneg (draw_bounds _ _ _).1]
    exact (draw_bounds _ _ _).2.trans (hs ω hw).le
  have hi : Integrable (A.indicator Y) μ := by
    rw [integrable_indicator_iff hm]
    refine Integrable.of_bound (hy.mono (ℱ.le _) le_rfl).aestronglyMeasurable (5*r^2) ?_
    filter_upwards [ae_restrict_mem hm] with ω hw
    have hl := (draw_bounds X n ω).1
    have hu := (draw_bounds X n ω).2.trans (hs ω hw).le
    rw [norm_eq_abs,abs_le]
    unfold Y
    constructor <;> nlinarith only [pow_le_pow_left₀ hl hu 2,mul_le_mul_of_nonneg_left hu hr.le,
      mul_nonneg hr.le hl,sq_nonneg (draw X n ω),sq_nonneg r]
  have hj : Integrable (A.indicator Z) μ :=
    (integrable_indicator_iff hm).mpr ((hd.const_mul _).sub (integrable_const _))
  have hy' := H.fresh n _ (hy.indicator ha)
  have hz' : IndepFun (A.indicator Z) (fun ω => (X n ω)^2) μ :=
    (H.fresh n _ (hz.indicator ha)).comp measurable_id (measurable_id.pow_const 2)
  obtain ⟨hx,hx'⟩ := bounded_integrable (H.measurable n) (H.bounded n)
  have hp : Integrable (fun ω => A.indicator Y ω * X n ω) μ := hy'.integrable_mul hi hx
  have hq : Integrable (fun ω => A.indicator Z ω * (X n ω)^2) μ := hz'.integrable_mul hj hx'
  have he : panel X r n A = fun ω => A.indicator Y ω * X n ω +
      A.indicator Z ω * (X n ω)^2 := by
    funext ω; by_cases hw : ω ∈ A
    · simp only [panel,indicator_of_mem hw,coupon,Y,Z]
    · simp only [panel,indicator_of_notMem hw,zero_mul,add_zero]
  rw [he]
  refine ⟨hp.add hq,?_⟩
  rw [integral_add hp hq,hy'.integral_fun_mul_eq_mul_integral hi.1 hx.1,H.centered,
      hz'.integral_fun_mul_eq_mul_integral hj.1 hx'.1,H.square,mul_zero,zero_add,integral_indicator hm]
  unfold Z
  rw [integral_sub (hd.const_mul _) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul]
  ring

assert_kernel_only Online.panel_mean

end TetraStereo.Engine.RingSaddle.Depth
