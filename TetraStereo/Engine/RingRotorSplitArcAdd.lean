import TetraStereo.Engine.RingRotorSplitArcPlane

/-! # The Gaussian sign formula from additivity on a half circle -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Real MeasureTheory ProbabilityTheory Set Filter Launch

theorem risk_zero : risk 0 = 0 := by
  have he : flip 0 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z =>
    not_lt_of_ge (mul_self_nonneg (ray 0 z))
  simp [risk, he]

theorem risk_pi : risk π = 1 := by
  have he : flip 0 π =ᵐ[plane] (Set.univ : Set (ℝ × ℝ)) := by
    filter_upwards [nonzero 0] with z hz
    change (ray 0 z * ray π z < 0) = True
    apply eq_true
    simp only [ray, cos_zero, sin_zero, cos_pi, sin_pi, zero_mul, one_mul, neg_mul, add_zero] at hz ⊢
    nlinarith [sq_pos_of_ne_zero hz]
  exact (measureReal_congr he).trans probReal_univ

private theorem turn {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : s+t ≤ π)
    (z : ℝ × ℝ) :
    (0 < ray 0 z * ray s z ∨ 0 < ray s z * ray (s+t) z) ∨
      (ray 0 z * ray s z = 0 ∧ ray s z * ray (s+t) z = 0) := by
  have ha := Real.sin_pos_of_pos_of_lt_pi hs (by linarith)
  have hb := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hc := Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg hs.le ht.le) hp
  have he : ray 0 z * ray s z * sin t + ray s z * ray (s+t) z * sin s =
      ray s z ^ 2 * sin (s+t) := by
    simp only [ray, cos_zero, sin_zero, sin_add, cos_add]
    linear_combination -(z.1 * (cos s * z.1 + sin s * z.2) * sin t) * cos_sq_add_sin_sq s
  have h := (mul_nonneg (sq_nonneg (ray s z)) hc)
  rw [← he] at h
  by_cases h₁ : 0 < ray 0 z * ray s z
  · exact Or.inl (Or.inl h₁)
  by_cases h₂ : 0 < ray s z * ray (s+t) z
  · exact Or.inl (Or.inr h₂)
  have h₃ := le_of_not_gt h₁
  have h₄ := le_of_not_gt h₂
  right
  constructor
  · refine h₃.eq_of_not_lt fun hh => ?_
    exact (not_lt_of_ge h) (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hh hb)
      (mul_nonpos_of_nonpos_of_nonneg h₄ ha.le))
  · refine h₄.eq_of_not_lt fun hh => ?_
    exact (not_lt_of_ge h) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg h₃ hb.le) (mul_neg_of_neg_of_pos hh ha))

private theorem signs {x y z : ℝ} (hy : y ≠ 0) (h : 0 < x*y ∨ 0 < y*z) :
    x*z < 0 ↔ x*y < 0 ∨ y*z < 0 := by
  have he : x*z < 0 ↔ x*y*(y*z) < 0 := by
    rw [show x*y*(y*z) = (x*z)*y^2 by ring]
    simpa using (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hy) (b := x*z) (c := 0)).symm
  rw [he]
  rcases h with h|h
  · rw [or_iff_right (not_lt_of_ge h.le)]
    simpa using (mul_lt_mul_iff_right₀ h (b := y*z) (c := 0))
  · rw [or_iff_left (not_lt_of_ge h.le)]
    simpa using (mul_lt_mul_iff_left₀ h (b := x*y) (c := 0))

theorem risk_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : s+t ≤ π) :
    risk (s+t) = risk s + risk t := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [risk_zero]
  rcases ht.eq_or_lt with rfl|ht
  · simp [risk_zero]
  have hd : Disjoint (flip 0 s) (flip s (s+t)) := by
    refine Set.disjoint_left.mpr fun z (h : ray 0 z * ray s z < 0)
      (g : ray s z * ray (s+t) z < 0) => ?_
    rcases turn hs ht hp z with (a|a)|a <;> linarith
  have he : flip 0 (s+t) =ᵐ[plane] (flip 0 s ∪ flip s (s+t) : Set (ℝ × ℝ)) := by
    filter_upwards [nonzero s] with z hn
    apply propext
    show ray 0 z * ray (s+t) z < 0 ↔ ray 0 z * ray s z < 0 ∨ ray s z * ray (s+t) z < 0
    rcases turn hs ht hp z with h|⟨h,g⟩
    · exact signs hn h
    have hz := (mul_eq_zero.mp h).resolve_right hn
    simp [hz,g]
  calc
    _ = _ := measureReal_congr he
    _ = _ := measureReal_union (μ := plane) hd (meas_flip _ _)
    _ = _ := by rw [increment s, add_sub_cancel_left]; rfl

assert_kernel_only risk_add
end TetraStereo.Engine.RingSaddle.Spectral.Arc
