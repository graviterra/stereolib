import TetraStereo.Engine.RingRotorSplitBoostMass

/-! # Relative positions, including arbitrary simultaneous recordings -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

variable (z : I × J → ℝ) (s : ℝ)

theorem score_shift : score C.axis (C.shift z s) = score C.axis z + s := by
  calc
    _ = score C.axis z + energy C.axis * s := by
      rw [score,score,energy,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold shift; ring
    _ = _ := by rw [C.unit_axis,one_mul]

omit [Nonempty I] in
theorem shift_physical (d : ℝ) (p : I × J) :
    C.shift z (Real.sqrt C.M * d) p = z p + Real.sqrt (C.m p.1) * (C.u p.2 * d) := by
  have hm : 0 < C.M := by
    letI : Nonempty I := ⟨p.1⟩
    exact C.Mpos
  have hp := Real.sqrt_pos.mpr hm
  unfold shift axis
  field_simp

theorem com_shift (j : J) :
    C.com (C.shift z s) j = C.com z j + C.u j * s / Real.sqrt C.M := by
  unfold com
  simp only [shift,axis,mul_add,Finset.sum_add_distrib,add_div]
  congr 1
  have h (i : I) : Real.sqrt (C.m i) * (Real.sqrt (C.m i) / Real.sqrt C.M * C.u j * s)
      = C.m i * (C.u j * s / Real.sqrt C.M) := by
    nth_rw 3 [← Real.sq_sqrt (C.mass_pos i).le]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ C.Mpos.ne'

theorem centered : C.relative (C.shift z s) = C.relative z := by
  funext p
  rw [relative,C.com_shift,shift,relative,axis,add_div]
  have hs := Real.sqrt_pos.mpr (C.mass_pos p.1)
  rw [show Real.sqrt (C.m p.1) / Real.sqrt C.M * C.u p.2 * s / Real.sqrt (C.m p.1) =
      C.u p.2 * s / Real.sqrt C.M by field_simp]
  ring

/-- Centering removes an arbitrary time-dependent common displacement
even when it is statistically dependent on the remaining trajectory. -/
theorem erased {T Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y : Ω → T → I × J → ℝ)
    (h : ∀ ω t, ∃ b, x ω t = C.shift (y ω t) b) :
    μ.map (fun ω t => C.relative (x ω t)) =
      μ.map (fun ω t => C.relative (y ω t)) := by
  congr 1
  funext ω t
  obtain ⟨b,hb⟩ := h ω t
  rw [hb,C.centered]

assert_kernel_only score_shift
assert_kernel_only shift_physical
assert_kernel_only com_shift
assert_kernel_only centered
assert_kernel_only erased

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
