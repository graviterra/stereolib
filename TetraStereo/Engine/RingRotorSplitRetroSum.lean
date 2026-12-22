import TetraStereo.Engine.RingRotorSplitRetroCoupon

/-! # Occupation identities for bounded observation windows -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

def ongoing (W : Ω → ℕ) (i : ℕ) := {ω | i < W ω}

theorem Rule.ongoing_seen (hv : Rule ℱ V) (i : ℕ) : MeasurableSet[ℱ i] (ongoing V i) := by
  have he : ongoing V i = {ω | V ω ≤ i}ᶜ := by ext; simp [ongoing]
  rw [he]
  exact (hv i).compl

variable {N : ℕ}

omit [MeasurableSpace Ω] in
theorem until_sum (F : ℕ → Ω → ℝ) (hn : ∀ ω, V ω ≤ N) (ω : Ω) :
    (∑ i ∈ Finset.range N, (ongoing V i).indicator (F i) ω) =
      ∑ i ∈ Finset.range (V ω), F i ω := by
  have h := Finset.sum_subset (f := fun i => (ongoing V i).indicator (F i) ω)
    (Finset.range_mono (hn ω)) (fun i _ hi => indicator_of_notMem
      (show ω ∉ ongoing V i from fun e => hi (Finset.mem_range.mpr e)) _)
  rw [← h]
  exact Finset.sum_congr rfl fun i hi =>
    indicator_of_mem (show ω ∈ ongoing V i from Finset.mem_range.mp hi) _

omit [MeasurableSpace Ω] in
theorem sum_saved (W : Ω → ℕ) (ω : Ω) (j : ℕ) :
    (∑ i ∈ Finset.range j, saved W i ω) = (j:ℝ) - (min j (W ω) : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,saved,Nat.cast_succ]
    split
    · rename_i h; rw [min_eq_right h,min_eq_right (by omega : W ω ≤ j+1)]; ring
    · rw [min_eq_left (by omega : j ≤ W ω),min_eq_left (by omega : j+1 ≤ W ω),
        Nat.cast_succ]; ring

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem Rule.sum_pay (hv : Rule ℱ V) (hn : ∀ ω, V ω ≤ N)
    (F : ℕ → Ω → ℝ) (hi : ∀ i, Integrable (F i) μ) :
    (∑ i ∈ Finset.range N, ∫ ω in ongoing V i, F i ω ∂μ) =
      ∫ ω, (∑ i ∈ Finset.range (V ω), F i ω) ∂μ := by
  have hm (i : ℕ) := ℱ.le i _ (hv.ongoing_seen i)
  simp_rw [← until_sum F hn]
  rw [integral_finset_sum _ (fun i _ => (hi i).indicator (hm i))]
  exact Finset.sum_congr rfl fun i _ => (integral_indicator (hm i)).symm

theorem Rule.sum_time (hv : Rule ℱ V) (hn : ∀ ω, V ω ≤ N) :
    (∑ i ∈ Finset.range N, μ.real (ongoing V i)) = fee μ V := by
  have h := hv.sum_pay (μ := μ) hn (fun _ _ => 1) (fun _ => integrable_const _)
  simpa [fee,setIntegral_const] using h

theorem Rule.sum_complete (hv : Rule ℱ V) (hn : ∀ ω, V ω ≤ N) {W : Ω → ℕ} (hw : Measurable W) :
    (∑ i ∈ Finset.range N, ∫ ω in ongoing V i, saved W i ω ∂μ) = fee μ V - fee μ (min V W) := by
  rw [hv.sum_pay hn _ (saved_int hw)]
  simp_rw [sum_saved]
  have hi := hv.count_int (μ := μ) hn
  have hm : Measurable (fun ω => min (V ω) (W ω)) := hv.meas.min hw
  have hj : Integrable (fun ω => ((min (V ω) (W ω):ℕ):ℝ)) μ := by
    apply hi.mono' ((measurable_from_nat (f := fun i : ℕ => (i:ℝ))).comp hm).aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    rw [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_left _ _)
  exact integral_sub hi hj

assert_kernel_only Rule.sum_time
assert_kernel_only Rule.sum_complete

end TetraStereo.Engine.RingSaddle.Depth
