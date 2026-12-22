import TetraStereo.Engine.RingRotorSplitDepthNewLower

/-! # Converse estimate with a linear overshoot correction -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

def premium (X : ℕ → Ω → ℝ) (K : ℝ) (n : ℕ) (ω : Ω) :=
  energy X n ω + K*span X n ω

omit [MeasurableSpace Ω] in
theorem increment_premium (ω : Ω) (n : ℕ) (hk : |X n ω| ≤ K) :
    span X (n+1) ω ≤ span X n ω + K ∧
    premium X K n ω + slope X n ω * X n ω + 2*(X n ω)^2 ≤ premium X K (n+1) ω := by
  obtain ⟨hl,hu⟩ := inside (X := X) ω (le_refl n)
  have h₀ := (abs_nonneg _).trans hk
  obtain ⟨hn,hp⟩ := abs_le.mp hk
  unfold premium energy span slope
  rw [low,high,pos_step]
  rcases le_total (pos X n ω + X n ω) (low X n ω) with h|h
  · rw [min_eq_right h,max_eq_left (h.trans (hl.trans hu))]
    constructor
    · linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ K-(low X n ω - (pos X n ω + X n ω)) by linarith)]
  rw [min_eq_left h]
  rcases le_total (pos X n ω + X n ω) (high X n ω) with g|g
  · rw [max_eq_left g]
    exact ⟨le_add_of_nonneg_right h₀,le_of_eq (by ring)⟩
  rw [max_eq_right g]
  constructor
  · linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr g)
    (show 0 ≤ K-(pos X n ω + X n ω - high X n ω) by linarith)]

omit [MeasurableSpace Ω] in
theorem premium_bound (hr : 0 < r) (v : ℝ) (n : ℕ) (ω : Ω)
    (hb : ∀ i, |X i ω| ≤ K) (hs : ∀ i < V ω, span X i ω < r) :
    (∑ i ∈ Finset.range n, trade X v i (active X r V i) ω) + 2*v*outlay V n ω ≤
      (r+K)^2 + K*(r+K) := by
  have h₀ := (abs_nonneg _).trans (hb 0)
  have aux (j : ℕ) : span X (min (V ω) j) ω ≤ r+K ∧
      (∑ i ∈ Finset.range j, trade X v i (active X r V i) ω) + 2*v*outlay V j ω ≤
      premium X K (min (V ω) j) ω := by
    induction j with
    | zero => simp [premium,energy,span,high,low,pos_zero,outlay,add_nonneg hr.le h₀]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      unfold outlay at ih ⊢
      by_cases hj : j < V ω
      · rw [min_eq_right hj.le] at ih
        have ha : ω ∈ active X r V j := ⟨hj,hs _ hj⟩
        rw [min_eq_right (Nat.succ_le_of_lt hj),Nat.cast_succ,trade,
          indicator_of_mem ha,indicator_of_mem ha,Pi.one_apply]
        have hu := increment_premium ω j (hb j)
        exact ⟨hu.1.trans (by linarith only [hs j hj]),by linarith only [ih.2,hu.2]⟩
      have ha : ω ∉ active X r V j := fun z => hj z.1
      rw [min_eq_left (le_of_not_gt hj)] at ih
      rw [min_eq_left (Nat.le_succ_of_le (le_of_not_gt hj)),trade,indicator_of_notMem ha,
        indicator_of_notMem ha]
      simpa using ih
  obtain ⟨hr',he⟩ := aux n
  refine he.trans ?_
  let i := min (V ω) n
  obtain ⟨hl,hu⟩ := inside (X := X) ω (le_refl i)
  have h1 : energy X i ω ≤ span X i ω ^ 2 := by
    unfold energy span
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  exact add_le_add (h1.trans (pow_le_pow_left₀ (sub_nonneg.mpr (hl.trans hu)) hr' _))
    (mul_le_mul_of_nonneg_left hr' h₀)

variable [IsProbabilityMeasure μ]

theorem Online.outlay_upper (H : Online μ ℱ X K v) (hv : Rule ℱ V) (hr : 0 < r)
    (hs : ∀ᵐ ω ∂μ, ∀ i < V ω, span X i ω < r) (n : ℕ) :
    2*v*(∫ ω, outlay V n ω ∂μ) ≤ (r+K)^2 + K*(r+K) := by
  obtain ⟨hi,hz⟩ := H.centered_trades hv hr n
  have hj := (hv.outlay_int (μ := μ) n).const_mul (2*v)
  have he := integral_mono_ae (hi.add hj) (integrable_const ((r+K)^2 + K*(r+K))) (by
    filter_upwards [H.toClock.ae_bound,hs] with ω hb h using premium_bound hr v n ω hb h)
  rw [integral_add' hi hj,hz,zero_add,integral_const_mul,integral_const,
    probReal_univ,one_smul] at he
  exact he

assert_kernel_only Online.outlay_upper
end TetraStereo.Engine.RingSaddle.Depth
