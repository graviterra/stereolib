import TetraStereo.Engine.RingRotorSplitExistJointWeak

/-! # Conditional marked law on every count stratum with all original fixed probes -/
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
  {k : ℕ} {ι : Type} [Fintype ι] {t : ι → ℝ}

open TopologicalSpace
local instance posMeasJntLimit : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelJntLimit : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem tracked_joint (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (ht : ∀ i, t i ∈ Ioo b d)
    (hz : ∀ i, t i ∉ turnSetList f b d) (φ : JointTest ι k) :
    Tendsto (fun n => jointValue ha (hn n) b d (L n) t φ (S n)
      (packet (response ha S N n) (L n) b d)) atTop
      (𝓝 (jointLimit φ (marks f b d) (labelNumber f b t))) := by
  let P n := packet (response ha S N n) (L n) b d
  have hp : Tendsto P atTop (𝓝 (marks f b d)) := (hs.transfer ha h hf hN hd.le).2
  have he : ∀ᶠ n in atTop, (P n).1 = (marks f b d).1 :=
    hp.fst_nhds.eventually ((isOpen_discrete {(marks f b d).1}).mem_nhds (mem_singleton _))
  by_cases hq : (marks f b d).1 = k
  · subst k
    have hc := packet_centers ha h hf hN hd hs
    have hdv := packet_dividers ha h hf hN hd hs
    have hw := hc.joint_full ha hn h hf hN hd hs hdv
      ((divider_partition hd hs hdv).mono fun _ hh => hh.inside) hp ht hz
    have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
    let j : ι → Fin ((marks f b d).1+1) := fun i => probeIndex (turnSetList f b d) (t i)
    have hj : (fun i => (j i).val) = labelNumber f b t := by
      ext i
      change _ = (turnSetList f b (t i)).card
      rw [labels_filter hs (ht i).2]
      rfl
    rw [← hj,← joint_integral j (marks f b d) rfl φ]
    refine hm.congr' ?_
    filter_upwards [he] with n hen
    change (∫ z, φ z ∂(source (N n)).map
      (jointRow ha (hn n) (S n) (dividersOf (marks f b d).1 b d (P n)) (L n)
        (atScale (marks f b d).1 (L n) (P n)) t (P n))) =
      jointValue ha (hn n) b d (L n) t φ (S n) (P n)
    rw [jointValue,if_pos hen,
      integral_map (jointRow_meas ha (hn n) _ _ _ _ _ _).aemeasurable
        φ.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [jointLimit,if_neg hq]
  refine tendsto_const_nhds.congr' (he.mono fun n h' => ?_)
  exact (if_neg (show (P n).1 ≠ k by rwa [h'])).symm

assert_kernel_only tracked_joint
end TetraStereo.Engine.RingSaddle.Vary.Anchor
