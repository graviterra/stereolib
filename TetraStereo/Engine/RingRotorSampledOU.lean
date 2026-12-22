import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorSampled
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact sampled free kinetic Ornstein–Uhlenbeck transition

For dq = v dt, dv = -v dt + dW, the endpoint (Q,V) has independent
coordinates (Q - c V, V) after a shear. This file takes the explicit Gaussian
transition formula as the model. Its identification with the SDE by Itô
integration is external. Both variances are proved strictly positive at every
positive lag. We construct the common Markov kernel and its infinite sampling
law, allowing arbitrary independent launch distributions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetraStereo.Engine.RingSaddle.Sampled

/-- Shear coefficient for the free process in friction and noise units. -/
def shear (t : ℝ) : ℝ := (1 - Real.exp (-t)) / (1 + Real.exp (-t))

/-- The conditional position variance is positive even at a very short lag. -/
theorem bridge_variance_pos {t : ℝ} (ht : 0 < t) : 0 < t - 2 * shear t := by
  let f := fun x : ℝ => x * (1 + Real.exp (-x)) - 2 * (1 - Real.exp (-x))
  have mono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun x hx => ?_
    · unfold f
      fun_prop
    rw [interior_Ici, mem_Ioi] at hx
    have hd := (hasDerivAt_id' x).neg.exp
    have hd' : HasDerivAt f
        (1 * (1 + Real.exp (-x)) + x * (Real.exp (-x) * -1) -
          2 * -(Real.exp (-x) * -1)) x :=
      ((hasDerivAt_id' x).mul (hd.const_add 1)).sub ((hd.const_sub 1).const_mul 2)
    have hi := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hx.ne') (Real.exp_pos (-x))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hi
    rw [hd'.deriv]
    linarith
  have h := mono self_mem_Ici (show t ∈ Ici 0 from ht.le) ht
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  rw [sub_pos, shear, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  exact sub_pos.mp h

theorem velocity_variance_pos {t : ℝ} (ht : 0 < t) :
    0 < (1 - Real.exp (-t) ^ 2) / 2 := by
  have h : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le h (by decide))) (by positivity)

/-- A Gaussian with a measurable mean parameter. -/
private def shifted (s : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 s)).map (fun p => p.2 + p.1)

private instance shifted_markov (s : ℝ≥0) : IsMarkovKernel (shifted s) := by
  unfold shifted
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem shifted_apply (s : ℝ≥0) (m : ℝ) : shifted s m = gaussianReal m s := by
  rw [shifted, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  change (gaussianReal 0 s).map (· + m) = gaussianReal m s
  rw [gaussianReal_map_add_const, zero_add]

/-- The exact free Gaussian transition at lag t, in dimension one. -/
def kinetic (t : ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (((shifted (t - 2 * shear t).toNNReal).comap
      (fun x : ℝ × ℝ => x.1 + shear t * x.2) (by fun_prop)) ×ₖ
   ((shifted ((1 - Real.exp (-t) ^ 2) / 2).toNNReal).comap
      (fun x : ℝ × ℝ => Real.exp (-t) * x.2) (by fun_prop))).map
    (fun p => (p.1 + shear t * p.2, p.2))

instance kinetic_markov (t : ℝ) : IsMarkovKernel (kinetic t) := by
  unfold kinetic
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem kinetic_apply (t : ℝ) (x : ℝ × ℝ) :
    kinetic t x =
      ((gaussianReal (x.1 + shear t * x.2) (t - 2 * shear t).toNNReal).prod
        (gaussianReal (Real.exp (-t) * x.2) ((1 - Real.exp (-t) ^ 2) / 2).toNNReal)).map
        (fun p => (p.1 + shear t * p.2, p.2)) := by
  rw [kinetic, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.comap_apply, Kernel.comap_apply, shifted_apply, shifted_apply]

private theorem gaussian_ac {s : ℝ≥0} (hs : 0 < s) (x y : ℝ) :
    gaussianReal x s ≪ gaussianReal y s :=
  (gaussianReal_absolutelyContinuous x hs.ne').trans (gaussianReal_absolutelyContinuous' y hs.ne')

/-- Domination in either order for every pair of launch points. -/
theorem kinetic_ac {t : ℝ} (ht : 0 < t) (x y : ℝ × ℝ) : kinetic t x ≪ kinetic t y := by
  rw [kinetic_apply, kinetic_apply]
  exact ((gaussian_ac (Real.toNNReal_pos.mpr (bridge_variance_pos ht)) _ _).prod
    (gaussian_ac (Real.toNNReal_pos.mpr (velocity_variance_pos ht)) _ _)).map (by fun_prop)

/-- All samples at t, 2t, ... from a random launch, including velocities. -/
abbrev freePhase (t : ℝ) (π : Measure (ℝ × ℝ)) : Measure (ℕ → ℝ × ℝ) :=
  phase (markovFuture (kinetic t)) (kinetic t ∘ₘ π)

/-- All samples of position only, starting at t. -/
abbrev freePositions (t : ℝ) (π : Measure (ℝ × ℝ)) : Measure (ℕ → ℝ) :=
  (freePhase t π).map (fun x n => (x n).1)

theorem free_sameNull {t : ℝ} (ht : 0 < t) (π ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    SameNull (freePhase t π) (freePhase t ρ) ∧
      SameNull (freePositions t π) (freePositions t ρ) := by
  have h : SameNull (kinetic t ∘ₘ π) (kinetic t ∘ₘ ρ) :=
    ⟨mixture_ac _ (kinetic_ac ht) π ρ, mixture_ac _ (kinetic_ac ht) ρ π⟩
  exact ⟨(phase_sameNull_iff (markovFuture (kinetic t))).mpr h,
    positions_sameNull (markovFuture (kinetic t)) h⟩

assert_kernel_only bridge_variance_pos
assert_kernel_only velocity_variance_pos
assert_kernel_only kinetic_markov
assert_kernel_only kinetic_apply
assert_kernel_only kinetic_ac
assert_kernel_only free_sameNull

end TetraStereo.Engine.RingSaddle.Sampled
