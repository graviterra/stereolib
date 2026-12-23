import TetraStereo.Engine.RingRotorSplitCaptureDivide
import TetraStereo.Engine.RingRotorSplitMatrixBinExpect

/-! # Testing local curves, retained switches and offsets jointly with the recorded response -/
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
local instance markTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance markTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

abbrev Test (k : ℕ) := BoundedContinuousFunction (Packet × Display k) ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Option ℕ} {X : Ω → ℕ → ℝ}

def probeValue (ha : 0 < α) (hm : covers 1 M) (b d x : ℝ) (φ : Test k) (s : ℕ → ℝ)
    (p : Packet) :=
  if p.1 = k then
    ∫ w, φ (p,displayed (dividersOf k b d p) x (atScale k x p) (actualPath ha s hm w)) ∂source M
  else 0

def limitValue (φ : Test k) (p : Packet) :=
  if p.1 = k then ∫ w, φ (p,limiting w) ∂standard (Fin (k+1)) else 0

omit [IsProbabilityMeasure μ] in
theorem probeValue_meas (hm : covers 1 M) (b d x : ℝ) (φ : Test k)
    (hx : ∀ i, Measurable fun ω => X ω i) {p : Ω → Packet} (hp : AEMeasurable p μ) :
    AEMeasurable (fun ω => probeValue ha hm b d x φ (SplitExit.walk (X ω)) (p ω)) μ := by
  let q := hp.mk p
  have hq : Measurable q := hp.measurable_mk
  have hq' : Measurable fun ω => probeValue ha hm b d x φ (SplitExit.walk (X ω)) (q ω) := by
    refine Measurable.ite (measurableSet_eq_fun hq.fst measurable_const) ?_ measurable_const
    refine path_expectation ha hm hx (fun ω g =>
      φ (q ω,displayed (dividersOf k b d (q ω)) x (atScale k x (q ω)) g)) ?_
    have ht : Measurable (fun y : Ω × C(ℝ,ℝ) => q y.1) := hq.comp measurable_fst
    exact φ.continuous.measurable.comp (ht.prodMk (displayed_joint
      ((continuous_dividers k b d).measurable.comp ht) measurable_const
      ((continuous_scale k x).measurable.comp ht) measurable_snd))
  refine hq'.aemeasurable.congr ?_
  filter_upwards [hp.ae_eq_mk] with ω he
  exact congrArg (probeValue ha hm b d x φ (SplitExit.walk (X ω))) he.symm

theorem limitValue_meas (φ : Test k) : Measurable (limitValue φ) := by
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ measurable_const
  exact (φ.continuous.measurable.comp (measurable_fst.prodMk
    (limiting_meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem probeValue_bound (hm : covers 1 M) (b d x : ℝ) (φ : Test k) (s : ℕ → ℝ) (p : Packet) :
    |probeValue ha hm b d x φ s p| ≤ ‖φ‖ := by
  unfold probeValue
  split
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
      (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)).trans ?_
    simp
  · rw [abs_zero]; exact norm_nonneg _

theorem limitValue_bound (φ : Test k) (p : Packet) :
    |limitValue φ p| ≤ ‖φ‖ := by
  unfold limitValue
  split
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
      (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)).trans ?_
    simp
  · rw [abs_zero]; exact norm_nonneg _

assert_kernel_only probeValue_meas
assert_kernel_only limitValue_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
