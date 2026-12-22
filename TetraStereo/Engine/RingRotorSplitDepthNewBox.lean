import TetraStereo.Engine.RingRotorSplitDepthNewBill

/-! # Optional sampling on a box known at a proposed online stop -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

def box (X : ℕ → Ω → ℝ) (V : Ω → ℕ) (L h δ : ℝ) (n : ℕ) :=
  {ω | V ω ≤ n ∧ high X (V ω) ω ≤ h-δ ∧ h-L+δ ≤ low X (V ω) ω}

theorem Online.box_seen (H : Online μ ℱ X K v) (hv : Rule ℱ V) (L h δ : ℝ) (n : ℕ) :
    MeasurableSet[ℱ n] (box X V L h δ n) := by
  have he : box X V L h δ n = ⋃ i ≤ n, {ω | V ω = i} ∩
      ({ω | high X i ω ≤ h-δ} ∩ {ω | h-L+δ ≤ low X i ω}) := by
    ext ω
    simp [box,and_left_comm]
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => ℱ.mono hi _ ?_
  exact (hv.atom i).inter ((measurableSet_le (H.extrema i).2 measurable_const).inter
    (measurableSet_le measurable_const (H.extrema i).1))

omit [MeasurableSpace Ω] in
theorem active_in_box (ω : Ω) (n : ℕ)
    (hw : ω ∈ box X V L h δ n) (he : V ω = n) :
    h-L+δ ≤ stopped X L h n ω := by
  obtain ⟨k,hk,hf,_,_⟩ := first (fun i => X i ω) L h n
  have hn := inside (X := X) ω (show k ≤ V ω by omega)
  exact (hw.2.2.trans hn.1).trans hf.ge

theorem Online.stopped_seen (H : Online μ ℱ X K v) (L h : ℝ) (n : ℕ) :
    Measurable[ℱ n] (stopped X L h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h₁ := ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl
    exact h₁.add (((live_measurable L h).comp h₁).mul (H.adapted n))

variable [IsProbabilityMeasure μ]

theorem Online.box_surplus (H : Online μ ℱ X K v) (hv : Rule ℱ V)
    (hh : h ∈ Icc 0 L) (δ : ℝ) (n : ℕ) :
    0 ≤ ∫ ω in box X V L h δ n, stopped X L h n ω - (h-L+δ) ∂μ := by
  let B := box X V L h δ
  have hm i : MeasurableSet (B i) := ℱ.le i _ (H.box_seen hv L h δ i)
  have hi i : Integrable (fun ω => stopped X L h i ω - (h-L+δ)) μ :=
    (bounded_integrable (stopped_measurable H.measurable L h i)
      (H.toClock.norm_bound hh i)).1.sub (integrable_const _)
  change 0 ≤ ∫ ω in B n, stopped X L h n ω - (h-L+δ) ∂μ
  rw [← integral_indicator (hm n)]
  induction n with
  | zero =>
    apply integral_nonneg
    intro ω
    by_cases ha : ω ∈ B 0
    · rw [indicator_of_mem ha]
      exact sub_nonneg.mpr (active_in_box ω 0 ha (Nat.eq_zero_of_le_zero ha.1))
    · rw [indicator_of_notMem ha]; exact le_rfl
  | succ n ih =>
    let Y := (B n).indicator (fun ω => live L h (stopped X L h n ω))
    have hy : Measurable[ℱ n] Y := ((live_measurable L h).comp
      (H.stopped_seen L h n)).indicator (H.box_seen hv L h δ n)
    have hY : Integrable Y μ := (live_int L h (stopped_measurable H.measurable L h n)).indicator (hm n)
    have hd := H.fresh n _ hy
    have hx := (bounded_integrable (H.measurable n) (H.bounded n)).1
    have hp : Integrable (fun ω => Y ω * X n ω) μ := hd.integrable_mul hY hx
    have hz := hd.integral_fun_mul_eq_mul_integral hY.1 hx.1
    rw [H.centered,mul_zero] at hz
    apply le_trans _ (integral_mono (((hi n).indicator (hm n)).add hp)
      ((hi (n+1)).indicator (hm _)) ?_)
    · simp only [Pi.add_apply,integral_add ((hi n).indicator (hm n)) hp,hz,add_zero]
      exact ih
    intro ω
    simp only [Pi.add_apply,Y]
    by_cases ha : ω ∈ B n
    · have hb : ω ∈ B (n+1) := ⟨Nat.le_succ_of_le ha.1,ha.2⟩
      rw [indicator_of_mem ha,indicator_of_mem ha,indicator_of_mem hb,step]
      exact le_of_eq (by ring)
    rw [indicator_of_notMem ha,indicator_of_notMem ha,zero_mul,add_zero]
    by_cases hb : ω ∈ B (n+1)
    · rw [indicator_of_mem hb]
      have hne : ¬V ω ≤ n := fun hx => ha ⟨hx,hb.2⟩
      exact sub_nonneg.mpr (active_in_box ω _ hb (le_antisymm hb.1 (lt_of_not_ge hne)))
    · rw [indicator_of_notMem hb]

assert_kernel_only Online.box_surplus
end TetraStereo.Engine.RingSaddle.Depth
