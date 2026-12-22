import TetraStereo.Engine.RingRotorSplitMatrixOne

/-! # Signed irregular shifts with arbitrary vanishing relative errors -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}

variable {κ : ℝ} {Z : ℕ → Ω → ℝ} {b a : ℕ → ℝ} {B D G : ℝ → ℝ} {c : ℝ}


open Power

theorem nonlinear {d s : ℕ → ℝ} (hk : 0 ≤ κ) (hd : ∀ n, d n ≠ 0) (hs : ∀ n, 0 ≤ s n)
    (ht : Tendsto d atTop (𝓝 0)) (hu : Tendsto s atTop (𝓝 0))
    (hw : ¬ Summable (fun n => cost κ (s n) (d n)))
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hr : ∀ h : ℕ → ℝ, (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n => s n / h n) atTop (𝓝 0) →
      let Y := fun n u => X n u / h n
      let b := fun n => h n ^ κ
      (∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → ∃ c, Limit μ Y b F c) ∧
      ∃ B D G c, Probe B D G ∧ c ≠ 0 ∧ Limit μ Y b D c) :
    Readable μ X d := by
  obtain ⟨h,H⟩ := window hk hd hs ht hu hw
  obtain ⟨hl,B,D,G,c,P,hc,he⟩ := hr h H.positive H.small H.smooth
  let Y := fun n u => X n u / h n
  have hT : Tests μ Y (fun n => h n ^ κ) :=
    ⟨fun n => Real.rpow_pos_of_pos (H.positive n) _,fun n => (hx n).div_const _,
      hi.comp (fun n z => z / h n) (fun _ => by fun_prop),hl⟩
  have hn n : d n / h n ≠ 0 := div_ne_zero (hd n) (H.positive n).ne'
  obtain ⟨f,hm,hf⟩ := one hT P hc he hn H.unit H.vanishes H.information
  let L := fun (y : ℕ → ℝ) n => y n / h n
  have hL : Measurable L := measurable_pi_lambda _ fun n => (measurable_pi_apply n).div_const _
  refine ⟨f ∘ L,hm.comp hL,?_⟩
  filter_upwards [hf] with u hu' y t hy
  apply hu' (L y) t
  refine hy.congr fun n => ?_
  unfold L Y
  rw [← sub_div,div_div_div_cancel_right₀ (H.positive n).ne']

assert_kernel_only nonlinear
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
