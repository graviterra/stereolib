import TetraStereo.Engine.RingRotorSplitExistJointTests
import TetraStereo.Engine.RingRotorSplitBiasNewRAudit

/-! # A measurable joint test of both kinds of velocity readings -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
open Launch (Bath)
local instance allProbeTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance allProbeTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Option ℕ} {X : Ω → ℕ → ℝ}

theorem jointValue_meas (hm : covers 1 M) (b d x : ℝ) (t : ι → ℝ) (φ : JointTest ι k)
    (hx : ∀ i, Measurable fun ω => X ω i) {p : Ω → Packet} (hp : AEMeasurable p μ) :
    AEMeasurable (fun ω => jointValue ha hm b d x t φ (SplitExit.walk (X ω)) (p ω)) μ := by
  let q := hp.mk p
  have hq : Measurable q := hp.measurable_mk
  have hq' : Measurable fun ω => jointValue ha hm b d x t φ (SplitExit.walk (X ω)) (q ω) := by
    refine Measurable.ite (measurableSet_eq_fun hq.fst measurable_const) ?_ measurable_const
    refine path_expectation ha hm hx (fun ω g =>
      φ (q ω,displayed (dividersOf k b d (q ω)) x (atScale k x (q ω)) g,fun i => g (t i*x))) ?_
    have ht : Measurable (fun y : Ω × C(ℝ,ℝ) => q y.1) := hq.comp measurable_fst
    exact φ.continuous.measurable.comp (ht.prodMk ((displayed_joint
      ((continuous_dividers k b d).measurable.comp ht) measurable_const
      ((continuous_scale k x).measurable.comp ht) measurable_snd).prodMk
      (measurable_pi_lambda _ fun i => (continuous_eval_const _).measurable.comp measurable_snd)))
  refine hq'.aemeasurable.congr ?_
  filter_upwards [hp.ae_eq_mk] with ω he
  exact congrArg (jointValue ha hm b d x t φ (SplitExit.walk (X ω))) he.symm


theorem jointLimit_meas (φ : JointTest ι k) :
    Measurable (fun y : Packet × (ι → ℕ) => jointLimit φ y.1 y.2) := by
  refine measurable_from_prod_countable_left fun j => ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ measurable_const
  have hm : Measurable (fun z : Packet × (ℕ → ℝ) =>
      φ (z.1,limiting (Arc.sample k z.2),fun i => z.2 (j i))) :=
    φ.continuous.measurable.comp (measurable_fst.prodMk
      ((limiting_meas.comp ((Arc.measurable_sample k).comp measurable_snd)).prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply (j i)).comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype ι] in
theorem jointValue_bound (hm : covers 1 M) (b d x : ℝ) (t : ι → ℝ) (φ : JointTest ι k) (s : ℕ → ℝ) (p : Packet) :
    |jointValue ha hm b d x t φ s p| ≤ ‖φ‖ := by
  unfold jointValue
  split
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
      (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)).trans ?_
    simp
  · rw [abs_zero]; exact norm_nonneg _

omit [Fintype ι] in
theorem jointLimit_bound (φ : JointTest ι k) (p : Packet) (j : ι → ℕ) :
    |jointLimit φ p j| ≤ ‖φ‖ := by
  unfold jointLimit
  split
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
      (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)).trans ?_
    simp
  · rw [abs_zero]; exact norm_nonneg _

assert_kernel_only jointValue_meas
assert_kernel_only jointLimit_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
