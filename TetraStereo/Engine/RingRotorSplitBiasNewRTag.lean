import TetraStereo.Engine.RingRotorSplitBiasNewRFamily

/-! # Attaching an auxiliary convergent scalar to the entire marked observation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRTag : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRTag : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
abbrev Tagged (k : ℕ) := BoundedContinuousFunction (ℝ × Packet × Display k) ℝ

def sliceTest (φ : Tagged k) (r : ℝ) : Test k :=
  φ.compContinuous ⟨fun z => (r,z),continuous_const.prodMk continuous_id⟩

theorem slice_bound (φ : Tagged k) (r : ℝ) : ‖sliceTest φ r‖ ≤ ‖φ‖ :=
  φ.norm_compContinuous_le _

variable {r : ℕ → ℝ} {u : ℝ}

set_option synthInstance.maxSize 320 in
theorem tagged_integral {P : ℕ → Packet} {p : Packet}
    {Y : ℕ → Bath → Display k} (hY : ∀ n, Measurable (Y n))
    (hr : Tendsto r atTop (𝓝 u)) (hp : Tendsto P atTop (𝓝 p))
    (hy : Tendsto (β := ProbabilityMeasure (Display k))
      (fun n => ⟨(source (N n)).map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩)
      atTop (𝓝 ⟨(standard (Fin (k+1))).map limiting,
        Measure.isProbabilityMeasure_map limiting_meas.aemeasurable⟩)) (φ : Tagged k) :
    Tendsto (fun n => ∫ w, φ (r n,P n,Y n w) ∂source (N n)) atTop
      (𝓝 (∫ w, φ (u,p,limiting w) ∂standard (Fin (k+1)))) := by
  let Z (y : Display k) := (u,p,y)
  letI : IsProbabilityMeasure ((standard (Fin (k+1))).map limiting) :=
    Measure.isProbabilityMeasure_map limiting_meas.aemeasurable
  have hz : Measurable Z := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hu (n) : Measurable fun w => (r n,P n,Y n w) :=
    measurable_const.prodMk (measurable_const.prodMk (hY n))
  have h := from_panel (μ := fun n => source (N n))
    (G := fun _ _ => univ) hY hu hz hy (fun _ _ _ _ => le_rfl)
    (fun _ => by simp) (ae_of_all _ fun _ _ ht _ _ hw =>
      (hr.comp ht).prodMk_nhds ((hp.comp ht).prodMk_nhds hw))
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  simp only [ProbabilityMeasure.coe_mk] at hm
  simp_rw [integral_map (hu _).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    Measure.map_map hz limiting_meas,
    integral_map (hz.comp limiting_meas).aemeasurable φ.continuous.measurable.aestronglyMeasurable] at hm
  exact hm

theorem tracked_tagged (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (hr : Tendsto r atTop (𝓝 u))
    (φ : ∀ k, Tagged k) :
    Tendsto (fun n => familyProbe ha (hn n) b d (L n) (fun i => sliceTest (φ i) (r n)) (S n)
      (packet (response ha S N n) (L n) b d)) atTop
      (𝓝 (familyLimit (fun i => sliceTest (φ i) u) (marks f b d))) := by
  let P n := packet (response ha S N n) (L n) b d
  have hp : Tendsto P atTop (𝓝 (marks f b d)) := (hs.transfer ha h hf hN hd.le).2
  have he : ∀ᶠ n in atTop, (P n).1 = (marks f b d).1 :=
    hp.fst_nhds.eventually ((isOpen_discrete {(marks f b d).1}).mem_nhds (mem_singleton _))
  have hc := packet_centers ha h hf hN hd hs
  have hdv := packet_dividers ha h hf hN hd hs
  have ht := hc.joint ha hn h hf hN hd hs hdv
    ((divider_partition hd hs hdv).mono fun _ hh => hh.inside)
  have hh := tagged_integral (N := N) (fun n => (displayed_meas ..).comp
    (actualPath_meas ha (S n) (hn n))) hr hp ht (φ (marks f b d).1)
  rw [familyLimit,limitValue,if_pos rfl]
  refine hh.congr' (he.mono fun n h' => ?_)
  change _ = familyProbe ha (hn n) b d (L n) (fun i => sliceTest (φ i) (r n)) (S n) (P n)
  rw [familyProbe,h',probeValue,if_pos h']
  rfl

assert_kernel_only tagged_integral
assert_kernel_only tracked_tagged
end TetraStereo.Engine.RingSaddle.Vary.Anchor
