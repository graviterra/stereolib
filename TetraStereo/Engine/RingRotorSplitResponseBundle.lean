import TetraStereo.Engine.RingRotorSplitResponseWeak
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurable representatives for the height and the L¹ response

Use countably many evaluation maps in the continuous component and
distances to a countable dense family in the integral component.
-/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Response
open Classical

abbrev Height (b d : ℝ) := C(↥(Icc b d),ℝ)
abbrev Slope (b d : ℝ) := Lp ℝ 1 (volume.restrict (Ioc b d))

scoped instance heightMeas (b d) : MeasurableSpace (Height b d) := borel _
scoped instance heightBorel (b d) : BorelSpace (Height b d) := ⟨rfl⟩
scoped instance slopeMeas (b d) : MeasurableSpace (Slope b d) := borel _
scoped instance slopeBorel (b d) : BorelSpace (Slope b d) := ⟨rfl⟩

def heightPath (b d : ℝ) (f : ℝ → ℝ) : Height b d :=
  if h : ContinuousOn f (Icc b d) then ⟨_,continuousOn_iff_continuous_restrict.mp h⟩ else 0

def slopePath (b d : ℝ) (g : ℝ → ℝ) : Slope b d :=
  if h : Integrable g (volume.restrict (Ioc b d)) then h.toL1 g else 0

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b d : ℝ}

theorem heightPath_eq {f : ℝ → ℝ} (h : ContinuousOn f (Icc b d)) (x : Icc b d) :
    heightPath b d f x = f x := by
  rw [heightPath,dif_pos h]; rfl

theorem slopePath_eq {g : ℝ → ℝ} (h : IntervalIntegrable g volume b d) :
    (slopePath b d g : ℝ → ℝ) =ᵐ[volume.restrict (Ioc b d)] g := by
  rw [slopePath,dif_pos (show Integrable g (volume.restrict (Ioc b d)) from h.1)]
  exact h.1.coeFn_toL1

theorem heightPath_meas {f : Ω → ℝ → ℝ} (hbd : b ≤ d)
    (h : ∀ᵐ ω ∂μ, ContinuousOn (f ω) (Icc b d))
    (hm : ∀ t ∈ Icc b d, Measurable fun ω => f ω t) :
    AEMeasurable (fun ω => heightPath b d (f ω)) μ := by
  letI : Nonempty (Icc b d) := ⟨⟨b,le_rfl,hbd⟩⟩
  let x := denseSeq ↥(Icc b d)
  let eval := fun (g : Height b d) (n : ℕ) => g (x n)
  have he : Measurable eval := measurable_pi_lambda _ fun n =>
    (continuous_eval_const (x n)).measurable
  have hi : Function.Injective eval := by
    intro g g' hgg
    apply DFunLike.coe_injective
    apply Continuous.ext_on (denseRange_denseSeq ↥(Icc b d)) g.continuous g'.continuous
    rintro _ ⟨n,rfl⟩
    exact congrFun hgg n
  apply (he.measurableEmbedding hi).aemeasurable_comp_iff.mp
  apply (measurable_pi_lambda _ (fun n => hm (x n) (x n).property)).aemeasurable.congr
  filter_upwards [h] with ω hw
  exact funext fun n => (heightPath_eq hw (x n)).symm

scoped instance slopeSC (b d) : SecondCountableTopology (Slope b d) := by
  letI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  unfold Slope
  infer_instance

set_option maxHeartbeats 600000 in
theorem slopePath_meas {g : Ω → ℝ → ℝ} {G : Ω × ℝ → ℝ}
    (hb : 0 < b)
    (h : ∀ᵐ ω ∂μ, IntervalIntegrable (g ω) volume b d)
    (hm : Measurable G) (he : ∀ᵐ ω ∂μ, ∀ t > 0, G (ω,t) = g ω t) :
    AEMeasurable (fun ω => slopePath b d (g ω)) μ := by
  let x := denseSeq (Slope b d)
  let eval := fun (v : Slope b d) (n : ℕ) => dist v (x n)
  have hem : Measurable eval := measurable_pi_lambda _ fun _ =>
    (continuous_id.dist continuous_const).measurable
  have hi : Function.Injective eval := by
    intro u v huv
    have eq : (fun t => dist u t) = (fun t => dist v t) := by
      apply Continuous.ext_on (denseRange_denseSeq (Slope b d))
        (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
      rintro _ ⟨n,rfl⟩
      exact congrFun huv n
    have h := congrFun eq v
    exact dist_eq_zero.mp (h.trans (dist_self v))
  apply (hem.measurableEmbedding hi).aemeasurable_comp_iff.mp
  let J := fun ω n => ∫ t in Ioc b d, dist (G (ω,t)) (x n t)
  have hj : Measurable J := by
    apply measurable_pi_lambda
    intro n
    exact (hm.dist ((Lp.stronglyMeasurable (x n)).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  apply hj.aemeasurable.congr
  filter_upwards [h,he] with ω hw hw'
  funext n
  change J ω n = dist (slopePath b d (g ω)) (x n)
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [slopePath_eq hw,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  rw [hw' t (hb.trans ht'.1),ht]

assert_kernel_only heightPath_meas
assert_kernel_only slopePath_meas
end TetraStereo.Engine.RingSaddle.Response
