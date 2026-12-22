import TetraStereo.Gaussian.RealDegree
import TetraStereo.Gaussian.ScalarColumnLaw

/-!
# Graviterra — triangular rounding to the integer degree law

Each real degree splits between the adjacent integers with weights
preserving its mean. Infinite degree retains its entire mass. The finite
identity comes from a second difference, the infinite one from the
limit of first differences. No finite first moment is required.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set Filter MeasureTheory ScalarIteration
open scoped Topology

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem triangle (x d : ℝ) :
    (hinge (x+1) d - hinge x d) - (hinge x d - hinge (x-1) d) =
      max (1 - |d-x|) 0 := by
  unfold hinge
  rcases le_total d x with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a),max_eq_left (by linarith : 0 ≤ x+1-d),
      max_eq_left (sub_nonneg.mpr a)]
    rw [max_def,max_def]
    split_ifs <;> linarith
  rw [abs_of_nonneg (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a),
    max_eq_right (by linarith : x-1-d ≤ 0)]
  simp only [sub_zero]
  congr 1
  linarith

theorem Represents.triangle (h : Represents μ f) (x : ℝ) :
    (f (x+1) - f x) - (f x - f (x-1)) = ∫ d, max (1 - |d-x|) 0 ∂μ := by
  letI := h.finite
  have e : f = transform μ := funext h.formula
  rw [e]
  unfold transform
  have a := integrable h.support
  have b : Integrable (fun d => hinge (x+1) d - hinge x d) μ := (a (x+1)).sub (a x)
  have c : Integrable (fun d => hinge x d - hinge (x-1) d) μ := (a x).sub (a (x-1))
  rw [← integral_sub (a (x+1)) (a x),← integral_sub (a x) (a (x-1)),← integral_sub b c]
  exact integral_congr_ae (Eventually.of_forall (RealDegree.triangle x))

theorem Represents.slope_limit (h : Represents μ f) :
    Tendsto (fun x => f (x+1) - f x) atTop (𝓝 (μ.real univ)) := by
  letI := h.finite
  have t : Tendsto (fun x => ∫ d, hinge (x+1) d - hinge x d ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun x =>
        ((hinge_continuous (x+1)).sub (hinge_continuous x)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => Eventually.of_forall fun d => ?_
      obtain ⟨a,b⟩ := difference (lt_add_one x).le d
      rw [Real.norm_eq_abs,abs_of_nonneg a]
      exact b.trans_eq (add_sub_cancel_left _ _)
    refine Eventually.of_forall fun d => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop d] with x hx
    rw [hinge,hinge,max_eq_left (by linarith : 0 ≤ x+1-d),max_eq_left (sub_nonneg.mpr hx)]
    linarith
  rw [integral_const,smul_eq_mul,mul_one] at t
  refine t.congr' (Eventually.of_forall fun x => ?_)
  change (∫ d, hinge (x+1) d - hinge x d ∂μ) = f (x+1) - f x
  rw [integral_sub (integrable h.support (x+1)) (integrable h.support x)]
  exact congrArg₂ (· - ·) (h.formula (x+1)).symm (h.formula x).symm

variable (h : Represents μ f) (p : DegreeLaw) (e : ∀ n : ℕ, f ((n:ℝ)+1) = p.transform n)
include h e

theorem Represents.rounding (k : ℕ) :
    p.mass k = ∫ d, max (1 - |d - ((k:ℝ)+1)|) 0 ∂μ := by
  rw [← h.triangle]
  have z (x : ℝ) (le : x ≤ 1) : f x = 0 := (h.formula x).trans (zero h.support le)
  cases k with
  | zero =>
    rw [DegreeLaw.mass_zero,← e,Nat.cast_zero,Nat.cast_one,zero_add,
      z 1 le_rfl,sub_self,z 0 zero_le_one]
    simp only [sub_zero]
  | succ k =>
    rw [DegreeLaw.mass_succ,← e (k+1+1),← e (k+1),← e k]
    simp only [Nat.cast_succ,add_sub_cancel_right]

theorem Represents.infinity : p.infinity = 1 - μ.real univ := by
  have a : Tendsto p.cdf atTop (𝓝 (1 - p.infinity)) :=
    p.total.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have b : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_succ] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have t : Tendsto p.cdf atTop (𝓝 (μ.real univ)) := by
    refine (h.slope_limit.comp b).congr' (Eventually.of_forall fun n => ?_)
    change f ((n:ℝ)+1+1) - f ((n:ℝ)+1) = p.cdf n
    rw [← DegreeLaw.step,← e,← e,Nat.cast_succ]
  linarith only [tendsto_nhds_unique a t]

omit e in
theorem Represents.samples_iff :
    (∀ n : ℕ, f ((n:ℝ)+1) = p.transform n) ↔
    ∀ k : ℕ, p.mass k = ∫ d, max (1 - |d - ((k:ℝ)+1)|) 0 ∂μ := by
  refine ⟨h.rounding p,?_⟩
  intro m
  have z (x : ℝ) (le : x ≤ 1) : f x = 0 := (h.formula x).trans (zero h.support le)
  suffices ∀ n : ℕ, f ((n:ℝ)+1) = p.transform n ∧ f ((n:ℝ)+1+1) = p.transform (n+1)
    from fun n => (this n).1
  intro n
  induction n with
  | zero =>
    have b := m 0
    rw [DegreeLaw.mass_zero,← h.triangle,Nat.cast_zero,zero_add,
      z 1 le_rfl,sub_self,z 0 zero_le_one] at b
    simp only [sub_zero] at b
    rw [Nat.cast_zero,zero_add,DegreeLaw.initial]
    exact ⟨z 1 le_rfl,b.symm⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.2,?_⟩
    have b := m (n+1)
    rw [DegreeLaw.mass_succ,← h.triangle,Nat.cast_succ,add_sub_cancel_right,ih.2,ih.1] at b
    exact (sub_left_inj.mp (sub_left_inj.mp b)).symm

#print axioms triangle
#print axioms Represents.triangle
#print axioms Represents.slope_limit
#print axioms Represents.rounding
#print axioms Represents.infinity
#print axioms Represents.samples_iff

end Graviterra.RealDegree
end
