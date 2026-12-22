import TetraStereo.Engine.RingRotorSplitDepthNew

/-! # A sharp, variance-normalized lower bound on the cost of crossing a range -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ]

def trade (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ) (A : Set Ω) (ω : Ω) :=
  A.indicator (slope X n) ω * X n ω +
    2*(A.indicator (1 : Ω → ℝ) ω * (X n ω)^2 - A.indicator (1 : Ω → ℝ) ω * v)

theorem Online.trade_mean (H : Online μ ℱ X K v) (n : ℕ) {A : Set Ω}
    (ha : MeasurableSet[ℱ n] A) (hr : 0 < r) (hb : ∀ ω ∈ A, span X n ω < r) :
    Integrable (trade X v n A) μ ∧ (∫ ω, trade X v n A ω ∂μ) = 0 := by
  have hi := (H.slope_seen n).indicator ha
  have hj : Measurable[ℱ n] (A.indicator (1 : Ω → ℝ)) :=
    (measurable_const (a := (1:ℝ))).indicator ha
  have hI := H.fresh n _ hi
  have hJ : IndepFun (A.indicator (1 : Ω → ℝ)) (fun ω => (X n ω)^2) μ :=
    (H.fresh n _ hj).comp measurable_id (measurable_id.pow_const 2)
  obtain ⟨hx,hy⟩ := bounded_integrable (H.measurable n) (H.bounded n)
  have hu : Integrable (A.indicator (slope X n)) μ := by
    apply Integrable.of_bound (hi.mono (ℱ.le _) le_rfl).aestronglyMeasurable (2*r)
    apply Eventually.of_forall
    intro ω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      exact (slope_le _ _).trans (by linarith only [hb ω h])
    · rw [indicator_of_notMem h,norm_zero]; positivity
  have hw : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator (ℱ.le _ _ ha)
  have hp : Integrable (fun ω => A.indicator (slope X n) ω * X n ω) μ :=
    hI.integrable_mul hu hx
  have hq : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω * (X n ω)^2) μ :=
    hJ.integrable_mul hw hy
  have hd : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω * (X n ω)^2 -
      A.indicator (1 : Ω → ℝ) ω * v) μ := hq.sub (hw.mul_const v)
  unfold trade
  refine ⟨hp.add (hd.const_mul 2),?_⟩
  rw [integral_add hp (hd.const_mul 2),integral_const_mul,integral_sub hq (hw.mul_const v),
      integral_mul_const,hI.integral_fun_mul_eq_mul_integral hu.1 hx.1,H.centered,
      hJ.integral_fun_mul_eq_mul_integral hw.1 hy.1,H.square]
  ring

def active (X : ℕ → Ω → ℝ) (r : ℝ) (V : Ω → ℕ) (n : ℕ) :=
  {ω | n < V ω ∧ span X n ω < r}

def prize (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :=
  if span X n ω < r then energy X n ω else r^2

omit [MeasurableSpace Ω] in
theorem prize_bound (X : ℕ → Ω → ℝ) (hr : 0 < r) (V : Ω → ℕ) (hv : 0 < v) (n : ℕ) (ω : Ω) :
    prize X r (min (V ω) n) ω ≤
      (∑ i ∈ Finset.range n, trade X v i (active X r V i) ω) + 2*v*(min (V ω) n : ℕ) := by
  induction n with
  | zero => simp [prize,span,energy,high,low,pos_zero,hr]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : n < V ω
    · rw [min_eq_right hn.le] at ih
      rw [min_eq_right (Nat.succ_le_of_lt hn),Nat.cast_succ]
      by_cases hh : span X n ω < r
      · have ha : ω ∈ active X r V n := ⟨hn,hh⟩
        rw [trade,indicator_of_mem ha,indicator_of_mem ha,Pi.one_apply]
        rw [prize,if_pos hh] at ih
        have h : prize X r (n+1) ω ≤ energy X (n+1) ω := by
          unfold prize
          split
          · exact le_rfl
          · rename_i g
            rw [crossing ω n hh (le_of_not_gt g)]
            exact pow_le_pow_left₀ hr.le (le_of_not_gt g) 2
        linarith only [ih,h,increment_energy (X := X) ω n]
      · have ha : ω ∉ active X r V n := fun z => hh z.2
        rw [trade,indicator_of_notMem ha,indicator_of_notMem ha]
        rw [prize,if_neg hh] at ih
        rw [prize,if_neg (not_lt.mpr ((le_of_not_gt hh).trans (span_mono ω (Nat.le_succ n))))]
        linarith
    · have ha : ω ∉ active X r V n := fun z => hn z.1
      rw [trade,indicator_of_notMem ha,indicator_of_notMem ha]
      rw [min_eq_left (le_of_not_gt hn)] at ih
      rw [min_eq_left (Nat.le_succ_of_le (le_of_not_gt hn))]
      simpa using ih

def early (X : ℕ → Ω → ℝ) (r : ℝ) (V : Ω → ℕ) (n : ℕ) :=
  {ω | V ω ≤ n ∧ span X (V ω) ω < r}

omit [IsProbabilityMeasure μ] in
theorem Online.active_seen (H : Online μ ℱ X K v) (hv : Rule ℱ V) (r : ℝ) (n : ℕ) :
    MeasurableSet[ℱ n] (active X r V n) := by
  have h : {ω | n < V ω} = {ω | V ω ≤ n}ᶜ := by ext; simp
  exact (h.symm ▸ (hv n).compl : MeasurableSet[ℱ n] {ω | n < V ω}).inter
    (measurableSet_lt (H.span_seen n) measurable_const)

theorem Online.centered_trades (H : Online μ ℱ X K v) (hv : Rule ℱ V) (hr : 0 < r) (n : ℕ) :
    let f := fun ω => ∑ i ∈ Finset.range n, trade X v i (active X r V i) ω
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = 0 := by
  have h i := H.trade_mean i (H.active_seen hv r i) hr (fun _ hw => hw.2)
  refine ⟨integrable_finset_sum _ (fun i _ => (h i).1),?_⟩
  dsimp only
  rw [integral_finset_sum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

assert_kernel_only prize_bound
assert_kernel_only Online.centered_trades
end TetraStereo.Engine.RingSaddle.Depth
