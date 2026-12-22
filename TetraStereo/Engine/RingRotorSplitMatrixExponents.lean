import TetraStereo.Engine.RingRotorSplitMatrixClassification

/-! # A sharp scalar recovery threshold, with and without smoothing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


open Power Directions
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ → ℝ}
    (hj : P.κ = 1 → P.left ≠ P.right)
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
    (hs : ∀ n, 0 ≤ s n) (hS : ∀ n, s n ≤ 1)
include hj hx hi hm hs hS



omit hj hx hi hm hs hS in
def Exact (μ : Measure Ω) (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) :=
  ∃ D : (ℕ → ℝ) → ℝ, Measurable D ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ, D (fun n => X n ω + b n*t) = t

theorem exact_iff (b : ℕ → ℝ) :
    Exact μ X b ↔ Diverges (fun n => cost P.κ (s n) (b n)) := by
  rw [Diverges,← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => cost_nonneg (hs n) _ _)]
  constructor
  · rintro ⟨D,hD,hd⟩ hv
    let f := fun (t : ℝ) (ω : Ω) n => X n ω + b n*t
    have he : μ.map (f 1) ≪ μ.map (f 0) :=
      (P.equivalent hx hi hm hs (fun n => b n*1) (fun n => b n*0) (by simpa using hv)).1
    have hm' (t : ℝ) : Measurable (f t) := measurable_pi_lambda _ fun n =>
      (hx n).add measurable_const
    have hd' (t : ℝ) : ∀ᵐ y ∂μ.map (f t), D y = t :=
      (ae_map_iff (hm' t).aemeasurable (measurableSet_eq_fun hD measurable_const)).mpr
        (hd.mono fun _ h => h t)
    haveI : IsProbabilityMeasure (μ.map (f 1)) :=
      Measure.isProbabilityMeasure_map (hm' 1).aemeasurable
    obtain ⟨_,h₁,h₀⟩ := ((hd' 1).and ((hd' 0).filter_mono he.ae_le)).exists
    exact one_ne_zero (h₁.symm.trans h₀)
  intro hd
  exact P.exact_read hj hx hi hm hd hs (fun n => (P.second (hx n) (hm n)).1)
    (V := variance id P.law + 1) (fun n => by
      rw [(P.second (hx n) (hm n)).2]
      exact add_le_add le_rfl (by simpa using pow_le_pow_left₀ (hs n) (hS n) 2))

theorem smoothed {b : ℕ → ℝ} {p q : ℝ} (hb : Size (fun i => |b i|) p) (hq : Size s q) :
    Exact μ X b ↔ p ≤ min (1/P.κ) ((1+(2-P.κ)*q)/2) :=
  (P.exact_iff hj hx hi hm hs hS b).trans (smoothed_phase P.small P.large.le hb hq hs)

theorem direct_phase {b : ℕ → ℝ} {p : ℝ} (hb : Size (fun i => |b i|) p)
    (hz : ∀ i, s i = 0) : Exact μ X b ↔ p ≤ 1/P.κ := by
  rw [P.exact_iff hj hx hi hm hs hS b]
  simp only [hz]
  exact unsmoothed_phase P.small P.large.le hb

assert_kernel_only exact_iff
assert_kernel_only smoothed
assert_kernel_only direct_phase
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
