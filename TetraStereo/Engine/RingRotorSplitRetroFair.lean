import TetraStereo.Engine.RingRotorSplitRetroFuture

/-! # A stopped look ahead has zero mean displacement on each prefix event -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable {z : ℝ}

theorem Online.draw_seen (H : Online μ ℱ X K v) (n : ℕ) :
    Measurable[ℱ n] (draw X n) := (H.extrema n).2.sub (H.pos_seen n)

theorem Online.look_seen (H : Online μ ℱ X K v) (n : ℕ) (L z : ℝ) (i : ℕ) :
    Measurable[ℱ (n+i)] (look X n L z i) := by
  induction i with
  | zero => exact (H.draw_seen n).neg
  | succ i ih =>
    have hm := ih.mono (ℱ.mono (Nat.le_succ _)) le_rfl
    exact hm.add (((live_measurable L z).comp hm).mul (H.adapted (n+i)))

variable [IsProbabilityMeasure μ]

theorem Online.bet (H : Online μ ℱ X K v) {A : Set Ω} {n : ℕ}
    (ha : MeasurableSet[ℱ n] A) (f : Ω → ℝ) (hm : Measurable[ℱ n] f)
    (hf : ∀ ω, |f ω| ≤ 1) :
    IntegrableOn (fun ω => f ω * X n ω) A μ ∧
    (∫ ω in A, f ω * X n ω ∂μ) = 0 := by
  have ha' := ℱ.le _ _ ha
  have hi : Integrable (A.indicator f) μ := by
    apply Integrable.indicator _ ha'
    exact (bounded_integrable (hm.mono (ℱ.le _) le_rfl) (Eventually.of_forall hf)).1
  have hj := (bounded_integrable (H.measurable n) (H.bounded n)).1
  have hh := H.fresh n _ (hm.indicator ha)
  have he : A.indicator (fun ω => f ω * X n ω) = fun ω => A.indicator f ω * X n ω := by
    funext ω; exact indicator_mul_left _ _ _
  rw [← integral_indicator ha',← integrable_indicator_iff ha',he]
  exact ⟨hh.integrable_mul hi hj,by rw [hh.integral_fun_mul_eq_mul_integral hi.1 hj.1,
    H.centered,mul_zero]⟩

theorem Online.look_fair (H : Online μ ℱ X K v) {A : Set Ω} {n : ℕ}
    (ha : MeasurableSet[ℱ n] A) (hb : ∀ ω ∈ A, span X n ω < r) (L z : ℝ) (j : ℕ) :
    IntegrableOn (look X n L z j) A μ ∧
    (∫ ω in A, look X n L z j ω ∂μ) = -(∫ ω in A, draw X n ω ∂μ) := by
  induction j with
  | zero =>
    have hi : IntegrableOn (draw X n) A μ := by
      refine Integrable.of_bound (((H.draw_seen _).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
        r ?_
      filter_upwards [ae_restrict_mem (ℱ.le _ _ ha)] with ω hw
      rw [norm_eq_abs,abs_of_nonneg (draw_bounds _ _ _).1]
      exact (draw_bounds _ _ _).2.trans (hb ω hw).le
    exact ⟨hi.neg,integral_neg _⟩
  | succ j ih =>
    have hx := H.bet (ℱ.mono (Nat.le_add_right n j) _ ha) _
      ((live_measurable L z).comp (H.look_seen n L z j)) (fun ω => by
        rcases live_cases L z (look X n L z j ω) with ⟨_,he⟩|⟨_,he⟩ <;> simp [he])
    have he : look X n L z (j+1) = fun ω =>
        look X n L z j ω + live L z (look X n L z j ω)*X (n+j) ω := rfl
    rw [he]
    simp only [Function.comp_apply] at hx
    exact ⟨ih.1.add hx.1,by rw [integral_add ih.1 hx.1,hx.2,add_zero,ih.2]⟩

assert_kernel_only Online.look_fair

end TetraStereo.Engine.RingSaddle.Depth
