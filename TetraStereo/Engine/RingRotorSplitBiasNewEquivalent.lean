import TetraStereo.Engine.RingRotorSplitBiasNewExhaustion

/-!
# Equivalence and domination on the full range curve

No ultimate-minimum decomposition, law for the complete list of turns,
or formula for its counting intensity is used. Squared drift midpoint
bounds continue null events down to any smaller strictly positive drift.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath
variable [IsProbabilityMeasure μ] {x y z : ℝ} {A : Set BrownianPath}

theorem Process.curve_order (P : Process μ ℱ B) (hx : 0 < x) (hxy : x ≤ y)
    (hA : MeasurableSet[entireCurve] A) :
    (P.law y).real A / y ≤ (P.law x).real A / x :=
  P.entire_bound (x := x) (y := y) (F := {t | t.2 / y ≤ t.1 / x})
    (isClosed_le (continuous_snd.div_const _) (continuous_fst.div_const _))
    (fun _ hc _ he => P.scaled_anti hc hx hxy he) hA

theorem Process.curve_domination (P : Process μ ℱ B) (hx : 0 < x) (hxy : x ≤ y)
    (hA : MeasurableSet[entireCurve] A) :
    (P.law y).real A ≤ y/x * (P.law x).real A := by
  have h := (div_le_iff₀ (hx.trans_le hxy)).mp (P.curve_order hx hxy hA)
  exact h.trans_eq (by ring)

private theorem optimize {a b : ℝ} (hy : 0 < y)
    (h : ∀ r, 2*r*b ≤ a + r^2*(1/y)) : y*b^2 ≤ a := by
  have he : (y*b)^2*(1/y) = y*b^2 := by field_simp
  specialize h (y*b)
  rw [he] at h
  linarith

/-- A reverse square-root comparison at the midpoint in squared drift. -/
theorem Process.curve_bridge (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (he : 2*z^2 = x^2+y^2) (hA : MeasurableSet[entireCurve] A) :
    y*((P.law z).real A/z)^2 ≤ (P.law x).real A/x := by
  apply optimize hy
  intro r
  apply P.entire_bound (x := x) (y := z)
    (F := {t | 2*r*(t.2/z) ≤ t.1/x + r^2*(1/y)}) _ _ hA
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact fun _ hc _ hs => P.scaled_mid hc hx hy hz he hs r

theorem Process.curve_null (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    (hA : MeasurableSet[entireCurve] A) (h : P.law x A = 0) : P.law y A = 0 := by
  let a : ℝ := 4/5
  have ha : 0 < a := by unfold a; norm_num
  have hlt : a < 1 := by unfold a; norm_num
  have hn (n : ℕ) : (P.law (a^n*x)).real A = 0 := by
    induction n with
    | zero => simp [measureReal_def,h]
    | succ n ih =>
      let u := a^n*x
      let v := √7/5*u
      have hu : 0 < u := by unfold u; positivity
      have hv : 0 < v := by unfold v; positivity
      have hz := mul_pos ha hu
      have hsq : 2*(a*u)^2 = u^2 + v^2 := by
        unfold a v
        rw [mul_pow (√7 / 5),div_pow,sq_sqrt (by norm_num)]
        ring
      have h' := P.curve_bridge hu hv hz hsq hA
      rw [show (P.law u).real A = 0 from ih, zero_div] at h'
      rw [pow_succ',mul_assoc]
      by_contra hn
      exact (mul_pos hv (sq_pos_of_ne_zero (div_ne_zero hn hz.ne'))).not_ge h'
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hlt).mul_const x
  rw [zero_mul] at hl
  obtain ⟨n,hn'⟩ := (hl.eventually (gt_mem_nhds hy)).exists
  have h' := P.curve_domination (show 0 < a^n*x by positivity) hn'.le hA
  rw [hn,mul_zero] at h'
  exact (measureReal_eq_zero_iff (measure_ne_top (P.law y) A)).mp
    (le_antisymm h' measureReal_nonneg)

def rangeCurve (ω : BrownianPath) (c : Ioi (0:ℝ)) := topAt atTime c ω

theorem rangeCurve_meas : Measurable[entireCurve] rangeCurve := by
  letI := entireCurve
  exact measurable_pi_lambda _ fun c => entireCurve_le.mp le_rfl c c.property

def Process.curveLaw (P : Process μ ℱ B) (k : ℝ) := (P.law k).map rangeCurve

instance Process.curveLaw_prob (P : Process μ ℱ B) (k : ℝ) :
    IsProbabilityMeasure (P.curveLaw k) :=
  Measure.isProbabilityMeasure_map (rangeCurve_meas.mono P.whole_sub le_rfl).aemeasurable

/-- Equivalence of the actual upper-curve distributions under all positive drifts. -/
theorem Process.curve_ac (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    P.curveLaw y ≪ P.curveLaw x := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  rw [curveLaw,curveLaw,Measure.map_apply hm hS,Measure.map_apply hm hS]
  exact P.curve_null hx hy (rangeCurve_meas hS)

assert_kernel_only Process.curve_ac
assert_kernel_only Process.curve_bridge
assert_kernel_only Process.curve_domination
end TetraStereo.Engine.RingSaddle.Wiener
