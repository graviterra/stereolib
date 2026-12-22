import TetraStereo.Engine.RingRotorSplitDepthNewOpposite
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # From weak convergence to expectation convergence using a known budget

The total cost is known in mean. Weak convergence gives two lower bounds
for nonnegative components. Their sum leaves no room for lost expectation.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ]
variable {F G : ℝ → Ω → ℝ} {f g : Ω → ℝ}

def ceilingTest (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  ⟨⟨fun x => min |x| n,by fun_prop⟩,by
    refine ⟨n,?_⟩
    intro x y
    rw [Real.dist_eq]
    change |min |x| (n:ℝ) - min |y| (n:ℝ)| ≤ n
    exact abs_le.mpr ⟨by linarith [min_le_right |y| (n:ℝ),show 0 ≤ min |x| (n:ℝ) by positivity],
      by linarith [min_le_right |x| (n:ℝ),show 0 ≤ min |y| (n:ℝ) by positivity]⟩⟩

theorem cap_distribution (hw : TendstoInDistribution F atTop f μ) (n : ℕ) :
    Tendsto (fun L => ∫ ω, min |F L ω| (n:ℝ) ∂μ) atTop
      (𝓝 (∫ ω, min |f ω| (n:ℝ) ∂μ)) := by
  have hz := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw.tendsto (ceilingTest n)
  have he (u : Ω → ℝ) (hu : AEMeasurable u μ) :
      (∫ x, ceilingTest n x ∂(μ.map u)) = ∫ ω, min |u ω| (n:ℝ) ∂μ := by
    rw [integral_map hu (ceilingTest n).continuous.measurable.aestronglyMeasurable]
    rfl
  simp_rw [ProbabilityMeasure.coe_mk,he (F _) (hw.forall_aemeasurable _),
    he f hw.aemeasurable_limit] at hz
  exact hz

theorem weak_lower (hw : TendstoInDistribution F atTop f μ)
    (hf : Integrable f μ) (hi : ∀ᶠ L in atTop, Integrable (F L) μ ∧ ∀ ω, 0 ≤ F L ω)
    {b : ℝ} (hb : b < ∫ ω, f ω ∂μ) : ∀ᶠ L in atTop, b < ∫ ω, F L ω ∂μ := by
  have ht : Tendsto (fun n : ℕ => ∫ ω, min |f ω| (n:ℝ) ∂μ) atTop
      (𝓝 (∫ ω, |f ω| ∂μ)) := by
    apply integral_tendsto_of_tendsto_of_monotone _ hf.abs
    · exact Eventually.of_forall fun ω i j hij => min_le_min le_rfl (Nat.cast_le.mpr hij)
    · apply Eventually.of_forall
      intro ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop |f ω|)] with i hi using (min_eq_left hi).symm
    · exact fun _ => hf.abs.inf (integrable_const _)
  have hn := hb.trans_le (integral_mono hf hf.abs (fun _ => le_abs_self _))
  obtain ⟨n,hc⟩ := (ht.eventually (Ioi_mem_nhds hn)).exists
  filter_upwards [(cap_distribution hw n).eventually (Ioi_mem_nhds hc),hi] with L hL h
  apply lt_of_lt_of_le hL
  refine integral_mono (show Integrable (fun ω => min |F L ω| (n:ℝ)) μ from
    h.1.abs.inf (integrable_const _)) h.1 ?_
  exact fun ω => (min_le_left _ _).trans (abs_of_nonneg (h.2 ω)).le

theorem weak_budget
    (hF : TendstoInDistribution F atTop f μ) (hG : TendstoInDistribution G atTop g μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hi : ∀ᶠ L in atTop, Integrable (F L) μ ∧ ∀ ω, 0 ≤ F L ω)
    (hj : ∀ᶠ L in atTop, Integrable (G L) μ ∧ ∀ ω, 0 ≤ G L ω)
    (h : Tendsto (fun L => (∫ ω, F L ω ∂μ) + ∫ ω, G L ω ∂μ) atTop
      (𝓝 ((∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ))) :
    Tendsto (fun L => ∫ ω, F L ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  refine tendsto_order.mpr ⟨fun _ hb => weak_lower hF hf hi hb,?_⟩
  intro b hb
  obtain ⟨d,hd,hb'⟩ := exists_between hb
  have hc : (∫ ω, g ω ∂μ) + d-b < ∫ ω, g ω ∂μ := by linarith
  have he := add_lt_add_left hd (∫ ω, g ω ∂μ)
  filter_upwards [weak_lower hG hg hj hc,h.eventually (Iio_mem_nhds he)] with L hu hv
  change (∫ ω, F L ω ∂μ) + (∫ ω, G L ω ∂μ) < d + (∫ ω, g ω ∂μ) at hv
  linarith

assert_kernel_only weak_budget
end TetraStereo.Engine.RingSaddle.Depth
