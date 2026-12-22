import TetraStereo.Engine.RingRotorSplitWidthScale

/-! # A common statement for exact energy and the stored widths -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

open Split Split.Storage
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (H : CompactSteps S)

omit [MeasurableSpace Ω] in
theorem transfer {ω : Ω} (hr : ω ∉ bounded X (fun n => 0 * √n))
    (hl : Sharp (fun n => -walk X n ω))
    (hs : ∀ i, S.a (i+1) / S.b (i+1) = exp (X i ω)) (H : CompactSteps S) :
    (¬ Summable (fun n => scale S (n+1)^2)) ∧
    (∀ c γ : ℝ, 0 < c → (Summable (fun n : ℕ =>
      exp (-c*((n:ℝ)+1)^γ) / |scale S (n+1)|) ↔ 1/2 < γ)) ∧
    (∀ (m : ℕ → ℝ) (s : ℝ), Power.Size m s → 0 ≤ s →
      ¬ Summable (fun n => m (n+1) / |scale S (n+1)|)) := by
  constructor
  · intro he
    have ht := (summable_nat_add_iff 1 (f := fun n => scale S n ^ 2)).mp he
    have h₀ := div_pos H.hlo (H.second 0)
    apply hr
    refine ⟨0,?_⟩
    filter_upwards [ht.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos h₀))] with n ha
    have ha' : |scale S n| < H.lo / S.b 0 :=
      lt_of_pow_lt_pow_left₀ 2 h₀.le ((sq_abs _).trans_lt ha)
    rw [telescope H hs] at ha'
    have h₁ := div_le_div_of_nonneg_right (H.b n).1 (H.second 0).le
    simp only [zero_mul,zero_add]
    by_contra! hh
    have hu := (one_lt_exp_iff.mpr hh).le
    exact (not_lt_of_ge (h₁.trans (le_mul_of_one_le_right (h₀.le.trans h₁) hu))) ha'
  constructor
  · intro c γ hc
    have h := (weighted H hs (fun n : ℕ => exp (-c*(n:ℝ)^γ))).trans
      (show Summable (fun n : ℕ => exp (-c*(n:ℝ)^γ) * exp (-walk X n ω)) ↔ 1/2 < γ from by
        simp_rw [← exp_add,neg_mul, ← sub_eq_neg_add]
        exact hl.stretched hc)
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).trans h)
  · intro m s hm hp
    exact fun hn => hl.power hm hp ((weighted H hs m).mp ((summable_nat_add_iff 1).mp hn))

theorem WalkLaw.series (h : WalkLaw μ X K) (hK : 0 < K) (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂μ, ∀ (S : Schedule ι), CompactSteps S →
      (∀ i, S.a (i+1) / S.b (i+1) = exp (X i ω)) →
      (¬ Summable (fun n => scale S (n+1)^2)) ∧
      (∀ c γ : ℝ, 0 < c → (Summable (fun n : ℕ =>
        exp (-c*((n:ℝ)+1)^γ) / |scale S (n+1)|) ↔ 1/2 < γ)) ∧
      (∀ (m : ℕ → ℝ) (s : ℝ), Power.Size m s → 0 ≤ s →
        ¬ Summable (fun n => m (n+1) / |scale S (n+1)|)) := by
  filter_upwards [h.both hK,measure_eq_zero_iff_ae_notMem.mp (h.crosses 0)] with ω hw hr S H hs
  exact transfer hr hw.2 hs H

assert_kernel_only WalkLaw.series
end TetraStereo.Engine.RingSaddle.Width
