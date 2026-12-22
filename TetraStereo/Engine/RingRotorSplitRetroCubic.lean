import TetraStereo.Engine.RingRotorSplitRetroWindow

/-! # A cubic drawdown potential that cancels at both range endpoints -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

def potential (r d : ℝ) := d^3-r*d^2

def coupon (r d x : ℝ) := (2*r*d-3*d^2)*x + (3*d-r)*x^2

theorem cubic_step (hr : 0 < r) {d x : ℝ} (hd : 0 ≤ d) (hx : |x| ≤ K) :
    |potential r (max (d-x) 0) - potential r d - coupon r d x| ≤
       K^3 + K*(r+K)*max (x-d) 0 := by
  have hk := (abs_nonneg _).trans hx
  have hb : |x^3| ≤ K^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  rcases le_total x d with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      mul_zero,add_zero,show potential r (d-x) - potential r d - coupon r d x = -x^3 by
        unfold potential coupon; ring,abs_neg]
    exact hb
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  have he : potential r 0 - potential r d - coupon r d x =
      -x^3 + (x-d)*(x-d+r)*(x-d) := by unfold potential coupon; ring
  have hy := sub_nonneg.mpr h
  have hc : x-d ≤ K := by linarith only [hd,(abs_le.mp hx).2]
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rwa [abs_neg]
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hc (by linarith) (by positivity) hk) hy

omit [MeasurableSpace Ω] in
theorem draw_step (hr : 0 < r) (n : ℕ) (ω : Ω) (hx : |X n ω| ≤ K) :
    |potential r (draw X (n+1) ω) - potential r (draw X n ω) -
       coupon r (draw X n ω) (X n ω)| ≤
    K^3 + K*(r+K)*(high X (n+1) ω - high X n ω) := by
  have h := cubic_step hr (draw_bounds X n ω).1 hx
  have he : draw X (n+1) ω = max (draw X n ω - X n ω) 0 := by
    unfold draw
    rw [high,pos_step,← max_sub_sub_right,sub_self]
    congr 1; ring
  have hf : high X (n+1) ω - high X n ω = max (X n ω - draw X n ω) 0 := by
    unfold draw
    rw [high,pos_step,← max_sub_sub_right,sub_self,max_comm]
    congr 1; ring
  rwa [he,hf]

omit [MeasurableSpace Ω] in
theorem cubic_sum (hr : 0 < r) (n : ℕ) (ω : Ω) (hw : ∀ i, |X i ω| ≤ K) :
    |potential r (draw X n ω) -
      ∑ i ∈ Finset.range n, coupon r (draw X i ω) (X i ω)| ≤
    K^3*n + K*(r+K)*high X n ω := by
  induction n with
  | zero => simp [draw,high,pos_zero,potential]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h := draw_step hr n ω (hw n)
    refine abs_le.mpr ?_
    obtain ⟨h1,h2⟩ := abs_le.mp h
    obtain ⟨h3,h4⟩ := abs_le.mp ih
    constructor <;> linarith only [h1,h2,h3,h4]

omit [MeasurableSpace Ω] in
theorem at_edge (hr : 0 < r) {n : ℕ} {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    (hp : ∀ i < n, span X i ω < r) :
    high X n ω ≤ r+K ∧ draw X n ω ≤ r+K ∧
    (r ≤ span X n ω → draw X n ω = 0 ∨ r ≤ draw X n ω) := by
  have hk := (abs_nonneg _).trans (hw 0)
  have hb : span X n ω ≤ r+K := by
    cases n with
    | zero => simp only [span,low,high]; linarith
    | succ n => exact (increment_premium ω n (hw n)).1.trans (add_le_add (hp _ (by omega)).le le_rfl)
  have hl := (inside (X := X) ω (Nat.zero_le n)).1
  rw [pos_zero] at hl
  refine ⟨by unfold span at hb; linarith,(draw_bounds _ _ _).2.trans hb,?_⟩
  intro hh
  cases n with
  | zero => exact Or.inl (by simp [draw,high,pos_zero])
  | succ n =>
    have hc := crossing ω n (hp n (by omega)) hh
    obtain ⟨hd,hu⟩ := inside (X := X) ω (le_refl (n+1))
    rcases eq_or_lt_of_le hu with he|he
    · exact Or.inl (sub_eq_zero.mpr he.symm)
    · right
      unfold span energy at *
      unfold draw
      have hz : pos X (n+1) ω = low X (n+1) ω := by
        by_contra! h
        have ht := lt_of_le_of_ne hd (Ne.symm h)
        nlinarith only [hc,mul_pos (sub_pos.mpr ht) (sub_pos.mpr he)]
      rwa [hz]

omit [MeasurableSpace Ω] in
theorem edge_potential (hr : 0 < r) {n : ℕ} {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    (hp : ∀ i < n, span X i ω < r) (z : ℝ) (hz : 0 ≤ z)
    (he : span X n ω < r → z = 1) :
    |potential r (draw X n ω)| ≤ K*(r+K)^2 + r^3*z := by
  obtain ⟨_,hb,hc⟩ := at_edge hr hw hp
  have hk := (abs_nonneg _).trans (hw 0)
  have hd := (draw_bounds X n ω).1
  unfold potential
  rw [show draw X n ω ^ 3 - r*draw X n ω ^ 2 =
    (draw X n ω - r)*draw X n ω ^ 2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (draw X n ω))]
  rcases lt_or_ge (span X n ω) r with h|h
  · have ht := (draw_bounds X n ω).2.trans h.le
    rw [he h,mul_one,abs_of_nonpos (sub_nonpos.mpr ht)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ K*(r+K)^2))
    rw [show r^3=r*r^2 by ring]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hd ht _) (sq_nonneg _) hr.le
  · rcases hc h with h'|h'
    · rw [h',zero_pow (by decide : 2 ≠ 0),mul_zero]; positivity
    · rw [abs_of_nonneg (sub_nonneg.mpr h')]
      exact (mul_le_mul (by linarith : draw X n ω - r ≤ K) (pow_le_pow_left₀ hd hb _)
        (sq_nonneg _) hk).trans (le_add_of_nonneg_right (by positivity))

assert_kernel_only cubic_sum
assert_kernel_only edge_potential

end TetraStereo.Engine.RingSaddle.Depth
