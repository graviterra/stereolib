import TetraStereo.Engine.RingRotorSplitBiasNewReadout

/-! # Every event of the coordinate sigma field can be classified uniformly -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open scoped symmDiff
variable {δ ε : ℝ} {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {W : (n : ℕ) → ℝ → Measure (RangeData × Y n)} [∀ n d, IsProbabilityMeasure (W n d)]

variable [IsProbabilityMeasure μ] {P : Process μ ℱ B}

theorem joint.generates (hw : joint P W) (hr : reads W) :
    (inferInstanceAs (MeasurableSpace RangeData)) =
      MeasurableSpace.generateFrom (testRing W) := by
  let m' := MeasurableSpace.generateFrom (testRing W)
  have hc (c : Ioi (0:ℝ)) : Measurable[m'] (fun a : RangeData => a c) := by
    letI := m'
    apply measurable_of_Iio
    intro x
    exact MeasurableSpace.measurableSet_generateFrom (hw.threshold hr c x)
  exact le_antisymm (iSup_le fun c => (hc c).comap_le) (MeasurableSpace.generateFrom_le (fun _ h => h.1))

theorem joint.classify (hw : joint P W) (hr : reads W) {S : Set RangeData}
    (hs : MeasurableSet S) : S ∈ testRing W := by
  refine ⟨hs,fun e he => ?_⟩
  obtain ⟨T,ht,hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := P.curveLaw 1) (test_ring W)
    ⟨{univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr (univ_test W),by simp⟩
    (hw.generates hr) hs (ENNReal.ofReal_pos.mpr (show 0 < e/4 by positivity))
  have h₁ : (P.curveLaw 1).real (T ∆ S) ≤ e/4 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  filter_upwards [ht.2 (e/2) (half_pos he)] with n hn
  obtain ⟨U,hu,hc⟩ := hn
  refine ⟨U,hu,fun d hd => ?_⟩
  have hm : errors S U ⊆ (Prod.fst ⁻¹' (T ∆ S)) ∪ errors T U := by
    intro p
    contrapose!
    simp only [mem_union,not_or,errors_iff,mem_preimage,mem_symmDiff]
    tauto
  refine (measureReal_mono hm).trans ((measureReal_union_le ..).trans ?_)
  linarith [hw.bound n hd (ht.1.symmDiff hs),hc d hd]

assert_kernel_only joint.classify
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
