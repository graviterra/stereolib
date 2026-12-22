import TetraStereo.Engine.RingRotorSplitWienerProcess
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic integration of a continuous path against a smooth weight

This is the mesh argument for the Gaussian transition. It takes place
pathwise, with no moment bound on the sup norm of the process.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set
namespace OU

variable {f F g : ℝ → ℝ} {t : ℝ}

theorem uniform_quadrature (ht : 0 ≤ t) (hd : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) (hg : Continuous g)
    (z : ℕ → ℕ → ℝ)
    (hz : ∀ n i, z n i ∈ Icc (tick t n i) (tick t n (i+1))) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1),
      (F (tick t n (i+1)) - F (tick t n i)) * g (z n i)) atTop
      (𝓝 (∫ x in (0:ℝ)..t, f x * g x)) := by
  let W := ∫ x in (0:ℝ)..t, |f x|
  have hw : 0 ≤ W := intervalIntegral.integral_nonneg ht (fun _ _ => abs_nonneg _)
  have hm : Tendsto (mesh t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let r := ε/(W+1)
  have hr : 0 < r := by unfold r; positivity
  have hw' : W*r < ε := by
    have he' : (W+1)*r = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) t) hg.continuousOn
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  filter_upwards [hm.eventually (gt_mem_nhds hδ)] with n hn
  have hi (k : ℝ → ℝ) (hk : Continuous k) :
      (∑ i ∈ Finset.range (n+1), ∫ x in tick t n i..tick t n (i+1), k x) =
        ∫ x in (0:ℝ)..t, k x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hk.intervalIntegrable _ _),
      tick_last, tick_zero]
  rw [dist_eq_norm, ← hi (fun x => f x * g x) (hf.mul hg), ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _) (lt_of_le_of_lt _ hw')
  unfold W
  rw [← hi (fun x => |f x|) hf.abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hu := tick_nonneg ht n i
  have hv : tick t n (i+1) ≤ t := by
    exact (tick_mono ht n (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans (tick_last t n).le
  have huv := tick_mono ht n (Nat.le_succ i)
  have hz' := hz n i
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hf.intervalIntegrable _ _),← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _ |>.mul_const _)
      ((show Continuous (fun x => f x * g x) from hf.mul hg).intervalIntegrable _ _),← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le huv _
    (hf.abs.intervalIntegrable _ _ |>.mul_const _)
  filter_upwards with x
  rintro ⟨h₁,h₂⟩
  have hh : dist (z n i) x < δ := by
    rw [Real.dist_eq, abs_lt]
    have hstep := tick_step t n i
    change mesh t n < δ at hn
    constructor <;> linarith [hz'.1,hz'.2]
  have hc' := hc (x := z n i) (y := x) ⟨hu.trans hz'.1,hz'.2.trans hv⟩ ⟨hu.trans h₁.le,h₂.trans hv⟩ hh
  rw [Real.dist_eq] at hc'
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hc'.le (abs_nonneg _)

def sumNoise (g w : ℝ → ℝ) (t : ℝ) (n k : ℕ) :=
  ∑ i ∈ Finset.range k, g (tick t n (i+1)) * (w (tick t n (i+1)) - w (tick t n i))

def sumVar (g : ℝ → ℝ) (t : ℝ) (n k : ℕ) :=
  ∑ i ∈ Finset.range k, (tick t n (i+1) - tick t n i) * g (tick t n (i+1)) ^ 2

def integrate (F f w : ℝ → ℝ) (t : ℝ) :=
  F t * w t - ∫ x in (0:ℝ)..t, f x * w x

theorem sumNoise_limit (ht : 0 ≤ t) (hd : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) (hg : Continuous g) (hz : g 0 = 0) :
    Tendsto (fun n => sumNoise F g t n (n+1)) atTop (𝓝 (integrate F f g t)) := by
  have h := uniform_quadrature ht hd hf hg (tick t)
    (fun n i => ⟨le_rfl,tick_mono ht n (Nat.le_succ i)⟩)
  apply (tendsto_const_nhds.sub h).congr
  intro n
  dsimp only [sumNoise]
  rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  have he := Finset.sum_range_sub (fun i => F (tick t n i) * g (tick t n i)) (n+1)
  rw [tick_zero, tick_last, hz, mul_zero, sub_zero] at he
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sumVar_limit (ht : 0 ≤ t) (hg : Continuous g) :
    Tendsto (fun n => sumVar g t n (n+1)) atTop (𝓝 (∫ x in (0:ℝ)..t, g x ^ 2)) := by
  simpa only [one_mul, id_eq] using
    uniform_quadrature ht (fun x => hasDerivAt_id' x) continuous_const (hg.pow 2)
      (fun n i => tick t n (i+1)) fun n i => ⟨tick_mono ht n (Nat.le_succ i),le_rfl⟩

assert_kernel_only sumNoise_limit
assert_kernel_only sumVar_limit
end OU
end TetraStereo.Engine.RingSaddle.Missing
