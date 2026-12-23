import TetraStereo.Engine.RingRotorSplitExistJointRecord

/-! # Joint weak limit with one Gaussian coordinate per complementary interval -/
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
local instance posMeasJntWeak : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelJntWeak : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


variable {R : ℕ → Fin (marks f b d).1 → ℝ} {A : ℕ → Fin ((marks f b d).1+1) → ℝ}
    {P : ℕ → Packet}

def jointLaw (p : Packet) (j : ι → Fin (k+1)) : ProbabilityMeasure (JointOutput ι k) :=
  ⟨(labels (jointTags j) : Measure _).map (jointLift p),
    Measure.isProbabilityMeasure_map (jointLift_meas p).aemeasurable⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem Centers.joint_full (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (H : Centers ha S N L f b d R)
    (hA : Tendsto A atTop (𝓝 (panelSites f b d))) (hi : ∀ᶠ n in atTop, ∀ i, A n i ∈ Icc b d)
    (hp : Tendsto P atTop (𝓝 (marks f b d))) (ht : ∀ i, t i ∈ Ioo b d)
    (hz : ∀ i, t i ∉ turnSetList f b d) :
    Tendsto (β := ProbabilityMeasure (JointOutput ι (marks f b d).1))
      (fun n => ⟨(source (N n)).map (jointRow ha (hn n) (S n) (A n) (L n) (R n) t (P n)),
        Measure.isProbabilityMeasure_map (jointRow_meas ha (hn n) _ _ _ _ _ _).aemeasurable⟩)
      atTop (𝓝 (jointLaw (marks f b d) (fun i => probeIndex (turnSetList f b d) (t i)))) := by
  let tag : ι → Fin ((marks f b d).1+1) := fun i => probeIndex (turnSetList f b d) (t i)
  let p := panelSites f b d
  let E n := actual ha (S n) (hn n)
  let X n := jointInput ha (N n) (S n) p (L n) t
  let G (j n : ℕ) := accurate (E n) b d p (L n) (R n) (width j) ∩
    {ω | (E n).covered (b*L n) (d*L n) (leftProbes (A n) (L n)) (rightProbes (A n) (L n)) ω}
  have hm (n) : Measurable (X n) := measurable_pi_lambda _ fun _ => (E n).measurable_Z _
  have H' := numbered_partition hd hs
  letI : IsProbabilityMeasure (labels (jointTags tag)).val :=
    (labels (jointTags tag)).property
  refine from_panel (ν := (labels (jointTags tag)).val) (G := G) hm
    (fun n => jointRow_meas ha (hn n) (S n) (A n) (L n) (R n) t (P n))
    (jointLift_meas (marks f b d)) ?_ ?_ ?_ ?_
  · refine (both_probes ha hn h hf hN hd hs t ht hz).congr fun n => ?_
    exact Subtype.ext (actual_panel ha (S n) (hn n) (fun i => Sum.elim p t i*L n)).symm
  · exact fun n _ _ hij => inter_subset_inter
      (accurate_mono (E n) (R n) (width_anti hij)) (Set.Subset.refl _)
  · intro j
    have hs' := ENNReal.tendsto_ofReal (moving_capture ha hn h hf hN hd hs hA hi)
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] at hs'
    have ht := (H.accuracy ha hn h hf hN hd hs (width_positive j)).add hs'
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _) ?_
    intro n
    simp only [G,compl_inter]
    exact measure_union_le _ _
  filter_upwards [joint_nonzero tag] with y hy
  intro n hn' w hw hx
  refine (hp.comp hn').prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
  · exact sequential_display (S := S ∘ n) (N := N ∘ n) (L := L ∘ n) (R := R ∘ n)
      (A := A ∘ n) (w := w) ha (fun i => hn (n i)) (h.large.comp hn') (fun j => h.scale (n j))
      H' (probe_window hs) (fun i => (H.limit i).comp hn') (hA.comp hn')
      (hn'.eventually (moving_partition hs hA hi)) hy (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx (Sum.inl i))
      (fun i => (hw i).1) (fun i => (hw i).2)
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx (Sum.inr i)

assert_kernel_only Centers.joint_full
end TetraStereo.Engine.RingSaddle.Vary.Anchor
