import TetraStereo.Engine.RingRotorSplitMatrixProfile

/-! # Three empirical scores along one deterministic subsequence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}

variable {κ : ℝ} {Z : ℕ → Ω → ℝ} {b a : ℕ → ℝ} {B D G : ℝ → ℝ} {c : ℝ}


def squared (a : ℕ → ℝ) := fun n => a n ^ 2

variable (T : Tests μ Z b) (ha : ∀ n, a n ≠ 0) (hu : ∀ n, |a n| ≤ 1)
  (hd : ¬ Summable (mass a b))
include T ha hu hd

theorem Tests.mean (hf : Continuous D) (hs : HasCompactSupport D) (hl : Limit μ Z b D c) :
    Tendsto (fun n => ∫ u, score (test (squared a) D Z) (mass a b) n u ∂μ)
      atTop (𝓝 c) := by
  have hi n : |squared a n| ≤ |a n| := by
    rw [squared,abs_of_nonneg (sq_nonneg _),← sq_abs]
    rw [sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu n)
  obtain ⟨_,hb⟩ := T.bound hf hs hi
  have hp n : 0 < mass a b n := mul_pos (sq_pos_of_ne_zero (ha n)) (T.positive n)
  let f := fun n => ∫ u, test (squared a) D Z n u ∂μ
  have ht : Tendsto (fun n => f n / mass a b n) atTop (𝓝 c) := by
    apply hl.congr
    intro n
    unfold f test squared mass
    rw [integral_const_mul,mul_div_mul_left _ _ (pow_ne_zero _ (ha n))]
  refine (prefix_ratio hp hd ht).congr fun n => ?_
  unfold score total
  rw [integral_div,integral_finset_sum _ fun j _ => (hb.ltwo j).integrable (by norm_num)]

theorem Tests.event (hf : Continuous D) (hs : HasCompactSupport D) (hl : Limit μ Z b D c)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ᵐ u ∂μ, Tendsto (fun n => score (test (squared a) D Z) (mass a b) (p (q n)) u)
        atTop (𝓝 c) := by
  have hi n : |squared a n| ≤ |a n| := by
    rw [squared,abs_of_nonneg (sq_nonneg _),← sq_abs]
    rw [sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu n)
  obtain ⟨_,hb⟩ := T.bound hf hs hi
  have hw n : 0 < mass a b n := mul_pos (sq_pos_of_ne_zero (ha n)) (T.positive n)
  obtain ⟨q,hq,he⟩ := ((hb.vanishes hw hd).comp hp).exists_seq_tendsto_ae
  refine ⟨q,hq.tendsto_atTop,?_⟩
  filter_upwards [he] with u hn
  have ht := (T.mean ha hu hd hf hs hl).comp (hp.comp hq.tendsto_atTop)
  simpa only [centered,Function.comp_apply,sub_add_cancel,zero_add] using hn.add ht

assert_kernel_only Tests.mean
assert_kernel_only Tests.event
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
