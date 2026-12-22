import TetraStereo.Engine.RingRotorSplitWidthFloor

/-! # Every deterministic upper envelope is a tail question -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {K c : ℝ}

def walk (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, X i ω

def bounded (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) :=
  {ω | ∃ C : ℝ, ∀ᶠ n in atTop, walk X n ω ≤ C + f n}

omit [MeasurableSpace Ω] in
theorem bounded_eq (f : ℕ → ℝ) (m : ℕ) :
    bounded X f =
    ⋃ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {ω |
      (∑ i ∈ Finset.Ico m n, X i ω) ≤ k + f n} := by
  ext ω
  simp only [bounded,mem_setOf_eq,mem_iUnion,mem_iInter]
  have h (n : ℕ) (hn : m ≤ n) :
      walk X m ω + (∑ i ∈ Finset.Ico m n, X i ω) = walk X n ω :=
    Finset.sum_range_add_sum_Ico (fun i => X i ω) hn
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (C - walk X m ω)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hC.and (eventually_ge_atTop m))
    exact ⟨k,N,fun n hn => by linarith [(hN n hn).1,h n (hN n hn).2]⟩
  · rintro ⟨k,N,hN⟩
    refine ⟨walk X m ω + k,?_⟩
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop N] with n hm hn
    linarith [h n hm,hN n hn]

omit [MeasurableSpace Ω] in
theorem bounded_tail (f : ℕ → ℝ) (X : ℕ → Ω → ℝ) :
    MeasurableSet[limsup (fun i => MeasurableSpace.comap (X i) inferInstance) atTop]
      (bounded X f) := by
  rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
  intro m
  let T := ⨆ i ≥ m, MeasurableSpace.comap (X i) inferInstance
  letI := T
  rw [bounded_eq f m]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  exact (comap_measurable (X i)).mono
    (le_iSup_of_le i (le_iSup_of_le (Finset.mem_Ico.mp hi).1 le_rfl)) le_rfl

theorem bounded_01 (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (f : ℕ → ℝ) :
    μ (bounded X f) = 0 ∨ μ (bounded X f) = 1 :=
  measure_zero_or_one_of_measurableSet_limsup_atTop (fun i => (hm i).comap_le)
    ((iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).mp hi) (bounded_tail f X)

assert_kernel_only bounded_01
end TetraStereo.Engine.RingSaddle.Width
