import TetraStereo.Engine.RingRotorSplitDonskerGlobal
import TetraStereo.Engine.RingRotorSplitProfilesClock
import TetraStereo.Engine.RingRotorSplitResponseProcess

/-! # Joint height, response, gains, signed roots and sharp profiles for actual iid clocks -/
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

local instance dIidMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dIidBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.iid_response {ι : Type*} [Countable ι] {C K : ι → ℝ}
    (H : Process ν ℱ B) (ha : 0 ≤ a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, Covers 1 (N n))
    (hb : 0 < b) (hd : b ≤ d) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    Tendsto (β := ProbabilityMeasure (Space b d ι))
      (fun n => ⟨μ.map (fun ω => bundle b d C (observation C K a (L n) (N n) (fun i => X i ω))),
        Measure.isProbabilityMeasure_map (bundle_meas ha (hp n) (hs n) hb hd C K A.meas)⟩)
      atTop (𝓝 ⟨ν.map (fun ω => bundle b d C (limitObs C K (track B ω))),
        Measure.isProbabilityMeasure_map (H.bundle_limit_meas hb hd C K)⟩) :=
  H.response_law ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd hc hk

assert_kernel_only Process.iid_response

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 500000 in
theorem Process.iid_probed_switch {ι : Type*} [Countable ι] {C K : ι → ℝ}
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, Covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    Tendsto (β := ProbabilityMeasure (Packet × Space b d ι))
      (fun n => ⟨μ.map (fun ω => (measuredPacket ha (L n) b d (N n) (fun i => X i ω),
        bundle b d C (observation C K a (L n) (N n) (fun i => X i ω)))),
        Measure.isProbabilityMeasure_map ((measuredPacket_meas ha (hp n) A.meas (hs n) hd.le).prodMk
          (bundle_meas ha.le (hp n) (hs n) hb hd.le C K A.meas))⟩)
      atTop (𝓝 ⟨ν.map (fun ω => (marks (track B ω) b d,
        bundle b d C (limitObs C K (track B ω)))),
        Measure.isProbabilityMeasure_map ((H.marks_meas hd.le (H.strict_tables hb hd)).prodMk
          (H.bundle_limit_meas hb hd.le C K))⟩) :=
  H.probed_switch_law ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd hc hk

assert_kernel_only Process.iid_probed_switch

theorem Process.iid_profiles
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ))
    (hb : 0 < b) (hd : b < d) (j : ℕ) (p q : ℝ) {t ε : ℝ}
    (ht : 0 < t) (ht' : t < 1/2) (he : 0 < ε) :
    Tendsto (fun n => μ {ω |
      let K := tail ha (SplitExit.walk (fun i => X i ω)) 0 (N n)
      ¬((∀ k ≤ j, Accurate K (b*L n) (d*L n) k p q ε) ∧
        Paired K (b*L n) (d*L n) t ε)}) atTop (𝓝 0) :=
  H.clock_profiles ha A.positive hl hs hn
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) hb hd j p q ht ht' he

assert_kernel_only Process.iid_profiles

end TetraStereo.Engine.RingSaddle.Wiener
