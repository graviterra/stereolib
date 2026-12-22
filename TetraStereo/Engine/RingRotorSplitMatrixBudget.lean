import TetraStereo.Engine.RingRotorSplitMatrixOutput
import TetraStereo.Engine.RingRotorSplitPowerJoint

/-! # Enlarging every observation scale without losing divergent information -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}


open Real

lemma retains (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w) :
    ¬ Summable (fun n => w n / (1+total w n)) := by
  have hp (n) : 0 < 1+total w n := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun j _ => hw j)
  have he (n) : log (1+total w (n+1)) - log (1+total w n) ≤ w n / (1+total w n) := by
    rw [← log_div (hp _).ne' (hp _).ne']
    refine (log_le_sub_one_of_pos (div_pos (hp _) (hp _))).trans_eq ?_
    have h₀ := hp n
    rw [total,sum_range_succ]
    change (1 + (total w n + w n)) / (1+total w n) - 1 = _
    field_simp
    ring
  have ht := tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hw).mp hd)
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => div_nonneg (hw n) (hp n).le).mpr
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_log_atTop.comp ht)
  have h := sum_le_sum (s := range n) (fun j _ => he j)
  rw [sum_range_sub (fun i => log (1 + total w i)),show total w 0 = 0 by simp [total],
    add_zero,log_one,sub_zero] at h
  exact h

theorem enlarge {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (ht : Tendsto x atTop (𝓝 0))
    (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w) :
    ∃ L : ℕ → ℝ, (∀ n, 1 ≤ L n) ∧ Tendsto L atTop atTop ∧
      Tendsto (fun n => L n * x n) atTop (𝓝 0) ∧
      ¬ Summable (fun n => w n / (L n)^2) := by
  let A := fun n => 1 + min (total w n) (x n)⁻¹
  have h₁ (n) : 1 ≤ A n := le_add_of_nonneg_right (le_min
    (sum_nonneg fun j _ => hw j) (inv_nonneg.mpr (hx n).le))
  have ha n := zero_lt_one.trans_le (h₁ n)
  have h₂ : Tendsto A atTop atTop := by
    have hv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hw).mp hd
    have hs := (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hx⟩ :
      Tendsto x atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hv.eventually (eventually_ge_atTop b), hs.eventually (eventually_ge_atTop b)]
      with n hn hn' using (le_min hn hn').trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun n => √(A n),fun n => one_le_sqrt.mpr (h₁ n),
    tendsto_sqrt_atTop.comp h₂,?_,?_⟩
  · have hu := ((ht.pow 2).add ht).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_zero] at hu
    apply squeeze_zero (fun n => mul_nonneg (sqrt_nonneg _) (hx n).le) _ hu
    intro n
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    have hb : A n ≤ 1+(x n)⁻¹ := add_le_add le_rfl (min_le_right _ _)
    have hh := hx n
    rw [mul_pow,sq_sqrt (ha n).le,sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by field_simp)
  · intro hs
    refine retains hw hd (Summable.of_nonneg_of_le
      (fun n => div_nonneg (hw n) (add_nonneg zero_le_one (sum_nonneg fun j _ => hw j)))
      (fun n => ?_) hs)
    rw [sq_sqrt (ha n).le]
    exact div_le_div_of_nonneg_left (hw n) (ha n) (add_le_add le_rfl (min_le_left _ _))

assert_kernel_only enlarge
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
