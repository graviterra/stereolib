import TetraStereo.Engine.RingRotorSplitCaptureCombined

/-! # Joint velocity profile and fixed-level law for iid clocks and arbitrary launch sequences -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance completeJointIidMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance completeJointIidBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


open Vary.Anchor

variable {ι : Type} [Fintype ι] {t : ι → ℝ}


def fittedTest {T : Option ℕ} (ha : 0 < a) (hp : covers 1 T) (b d x u : ℝ)
    (t : ι → ℝ) (φ : ∀ k, JointTest ι k) (s : ℕ → ℝ) (p : Packet) :=
  ∫ w, φ p.1 (p, displayed (dividersOf p.1 b d p) x (atScale p.1 x p) (fittedError ha s hp u w),
    fun i => fittedError ha s hp u w (t i*x)) ∂source T

omit [Fintype ι] in
theorem fittedTest_eq {T : Option ℕ} (ha : 0 < a) (hp : covers 1 T) (b d x u : ℝ)
    (t : ι → ℝ) (φ : ∀ k, JointTest ι k) (s : ℕ → ℝ) (p : Packet) :
    fittedTest ha hp b d x u t φ s p = completeTest ha hp b d x t φ s p := by
  unfold fittedTest completeTest jointValue
  rw [if_pos rfl]
  apply integral_congr_ae
  filter_upwards [simultaneous ha s hp] with w hw
  simp only [hw u]

/-- The same normal sequence is used for the limiting local paths,
retention flags, signed offsets and the entire fixed-level vector. -/
theorem Process.iid_joint_velocity
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ) (ht : ∀ i, t i ∈ Ioo b d)
    (φ : ∀ k, JointTest ι k) {C : ℝ} (hC : ∀ k, ‖φ k‖ ≤ C) :
    Tendsto (fun n => ∫ ω, fittedTest ha (hp n) b d (L n) (u n) t φ
      (SplitExit.walk (fun i => X i ω)) (measuredPacket ha (L n) b d (N n) (fun i => X i ω)) ∂μ)
      atTop (𝓝 (∫ ω, completeLimit φ (marks (track B ω) b d) (labelNumber (track B ω) b t) ∂ν)) := by
  simp_rw [fittedTest_eq]
  exact H.all_observations ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd ht φ hC

assert_kernel_only Process.iid_joint_velocity
end TetraStereo.Engine.RingSaddle.Wiener
