import TetraStereo.Engine.RingRotorSplitMatrixSecond

/-! # A scalar decoder with no extraneous moment or decay assumptions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


open Power
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {d s : ℕ → ℝ}
    (hj : P.κ = 1 → P.left ≠ P.right)
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
    (hd : ¬ Summable (fun n => cost P.κ (s n) (d n))) (hs : ∀ n, 0 ≤ s n)
include hj hx hi hm hd hs


theorem full (hS : ∀ n, s n ≤ 1) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ n, d (i n) ≠ 0) ∧ Readable μ (X ∘ i) (d ∘ i) := by
  refine P.general hj hx hi hm hd hs (fun n => (P.second (hx n) (hm n)).1)
      (V := variance id P.law + 1) (fun n => ?_)
  rw [(P.second (hx n) (hm n)).2]
  exact add_le_add le_rfl (by simpa using pow_le_pow_left₀ (hs n) (hS n) 2)

theorem recovered (hS : ∀ n, s n ≤ 1) : Readable μ X d := by
  obtain ⟨i,hmi,_,D,hmD,hD⟩ := P.full hj hx hi hm hd hs hS
  refine ⟨fun y => D (y ∘ i), hmD.comp (measurable_pi_lambda _ fun n => measurable_pi_apply (i n)),?_⟩
  filter_upwards [hD] with u hu y t ht
  exact hu (y ∘ i) t (ht.comp hmi.tendsto_atTop)

assert_kernel_only full
assert_kernel_only recovered
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
