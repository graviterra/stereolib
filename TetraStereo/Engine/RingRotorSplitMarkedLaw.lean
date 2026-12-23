import TetraStereo.Engine.RingRotorSplitMarkedMeas
import TetraStereo.Engine.RingRotorSplitRecordsChain

/-! # Joint molecular switching law under weak convergence of the interpolated clocks -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Process.marked_law
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) :
    Tendsto (β := ProbabilityMeasure Packet)
      (fun n => ⟨μ.map (fun ω => measuredPacket ha (L n) b d (N n) (X n ω)),
        Measure.isProbabilityMeasure_map (measuredPacket_meas ha (hp n) (hX n) (hs n) hd.le)⟩)
      atTop (𝓝 ⟨ν.map (fun ω => marks (track B ω) b d),
        Measure.isProbabilityMeasure_map (H.marks_meas hd.le (H.strict_tables hb hd))⟩) := by
  apply mapping_laws hm hm' hLaw
    (fun n => measuredPacket_meas ha (hp n) (hX n) (hs n) hd.le)
    (H.marks_meas hd.le (H.strict_tables hb hd))
  filter_upwards [H.strict_tables hb hd,hz] with ω ht he
  intro r hr w hw
  have h := on_nodes (f := track B ω) hu hv hl hs hr he hw
  have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
  exact (strictOn.transfer ht ha h (H.continuous ω) hn' hd.le).2

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
/-- On the height space the same proof gives joint convergence of all outputs,
including countably many probes, without any extra independence. -/
theorem Process.probed_switch_law {ι : Type*} [Countable ι] {C K : ι → ℝ}
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    Tendsto (β := ProbabilityMeasure (Packet × Space b d ι))
      (fun n => ⟨μ.map (fun ω => (measuredPacket ha (L n) b d (N n) (X n ω),
        bundle b d C (observation C K a (L n) (N n) (X n ω)))),
        Measure.isProbabilityMeasure_map ((measuredPacket_meas ha (hp n) (hX n) (hs n) hd.le).prodMk
          (bundle_meas ha.le (hp n) (hs n) hb hd.le C K (hX n)))⟩)
      atTop (𝓝 ⟨ν.map (fun ω => (marks (track B ω) b d,
        bundle b d C (limitObs C K (track B ω)))),
        Measure.isProbabilityMeasure_map ((H.marks_meas hd.le (H.strict_tables hb hd)).prodMk
          (H.bundle_limit_meas hb hd.le C K))⟩) := by
  apply mapping_laws hm hm' hLaw
    (fun n => (measuredPacket_meas ha (hp n) (hX n) (hs n) hd.le).prodMk
      (bundle_meas ha.le (hp n) (hs n) hb hd.le C K (hX n)))
    ((H.marks_meas hd.le (H.strict_tables hb hd)).prodMk (H.bundle_limit_meas hb hd.le C K))
  filter_upwards [H.strict_tables hb hd,hz,H.path,
    H.response_sequence ha.le hv hl hs hn hp hu hz hc hk] with ω ht he hf hg
  intro r hr w hw
  have h := on_nodes (f := track B ω) hu hv hl hs hr he hw
  have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
  refine (strictOn.transfer ht ha h (H.continuous ω) hn' hd.le).2.prodMk_nhds
    (bundle_tendsto (hg r hr w hw) hb hd.le hc ?_ ?_)
  · exact fun i => (observation_regular ha.le (hp _) (hs _) b d C K _).1
  · exact fun t ht' => (hf.high_cont (hb.trans_le ht'.1)).continuousWithinAt

assert_kernel_only Process.marked_law
assert_kernel_only Process.probed_switch_law
end TetraStereo.Engine.RingSaddle.Wiener
