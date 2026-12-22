import TetraStereo.Engine.RingRotorSplitZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two computations of the dimensionless bias information

The input to the first is the expected likelihood curvature. The second
uses the mean squared score of the two switch intensities. Their integrands
differ by an exact derivative. We keep both endpoint terms.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Fisher
open Real Filter Topology Set MeasureTheory

def h (x : ℝ) := 1 / sinh x ^ 2
def c (x : ℝ) := cosh x / sinh x
def up (x : ℝ) := (1 + c x - x*h x)/2
def hazard (x : ℝ) :=
  up x * (c x - 1) * (1 - x*(c x + 1))^2 +
  (1-up x) * (c x + 1) * (1 - x*(c x - 1))^2
def curvature (x : ℝ) := x*h x*(1-x^2*h x)
def mainTerm (x : ℝ) := (2/3 : ℝ)*x^3 / sinh x ^ 2
def density (k x : ℝ) := curvature x + k*(2*x*h x - 2*x^2*h x*c x)
def boundary (k x : ℝ) :=
  x^3*h x*c x/3 + (1/2+k)*(x^2*h x)

theorem c_sq {x : ℝ} (hx : 0 < x) : c x ^ 2 = 1 + h x := by
  have hs := sinh_pos_iff.mpr hx
  rw [c, div_pow, cosh_sq, h]
  field_simp

theorem hazard_eq {x : ℝ} (hx : 0 < x) : hazard x = density (-1) x := by
  unfold hazard up density curvature
  rw [show h x = c x^2-1 by linarith [c_sq hx]]
  ring

theorem deriv_c {x : ℝ} (hx : 0 < x) : HasDerivAt c (-h x) x := by
  have hs := sinh_pos_iff.mpr hx
  convert (hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs.ne' using 1
  rw [h]
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq x]

theorem deriv_h {x : ℝ} (hx : 0 < x) : HasDerivAt h (-2*h x*c x) x := by
  have hs := sinh_pos_iff.mpr hx
  convert (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_sinh x).pow 2)
    (by simpa using hs.ne') using 1
  unfold c h
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem deriv_boundary (k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundary k) (density k x - mainTerm x) x := by
  have hi := hasDerivAt_id' x
  have hm : mainTerm x = 2/3*x^3*h x := by unfold mainTerm h; ring
  convert ((((hi.pow 3).mul (deriv_h hx)).mul (deriv_c hx)).div_const 3).add
    (((hi.pow 2).mul (deriv_h hx)).const_mul (1/2+k)) using 1
  rw [hm, density, curvature]
  norm_num [Pi.pow_apply, Pi.mul_apply]
  nlinarith only [congrArg (fun z => x^3*h x*z) (c_sq hx)]

theorem boundary_zero (k : ℝ) :
    Tendsto (fun x : ℝ => boundary k (1/x)) atTop (𝓝 (5/6+k)) := by
  have h0 : Tendsto (fun x : ℝ => 1/x) atTop (𝓝[≠] 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0)
  have hs : Tendsto (fun x : ℝ => x/sinh x) (𝓝[≠] 0) (𝓝 1) := by
    have hr : ∀ᶠ x : ℝ in 𝓝[≠] 0, sinh x ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using (show x ≠ 0 from hx)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hr).mp
      (Real.isEquivalent_sinh.symm.mono nhdsWithin_le_nhds)
  have ht := hs.comp h0
  have hc := (continuous_cosh.tendsto 0).comp (h0.mono_right nhdsWithin_le_nhds)
  rw [cosh_zero] at hc
  have hv := (((ht.pow 3).mul hc).div_const 3).add ((ht.pow 2).const_mul (1/2+k))
  rw [show (1:ℝ)^3*1/3 + (1/2+k)*1^2 = 5/6+k by ring] at hv
  refine hv.congr (fun x => ?_)
  simp only [Function.comp_apply, boundary, c, h]
  ring

theorem boundary_top (k : ℝ) : Tendsto (boundary k) atTop (𝓝 0) := by
  have he := tendsto_exp_neg_atTop_nhds_zero
  have hs : Tendsto (fun x => sinh x * exp (-x)) atTop (𝓝 (1/2)) := by
    have hv := ((tendsto_const_nhds (x := (1:ℝ))).sub (he.pow 2)).div_const 2
    norm_num at hv
    refine hv.congr (fun x => ?_)
    rw [Real.sinh_eq, div_mul_eq_mul_div, sub_mul, ← Real.exp_add]
    simp [sq]
  have hc : Tendsto (fun x => cosh x * exp (-x)) atTop (𝓝 (1/2)) := by
    have hv := ((tendsto_const_nhds (x := (1:ℝ))).add (he.pow 2)).div_const 2
    norm_num at hv
    refine hv.congr (fun x => ?_)
    rw [Real.cosh_eq, div_mul_eq_mul_div, add_mul, ← Real.exp_add]
    simp [sq]
  have hq : Tendsto c atTop (𝓝 1) := by
    have hv := hc.div hs (by norm_num)
    norm_num at hv
    exact hv.congr (fun x => mul_div_mul_right _ _ (Real.exp_pos (-x)).ne')
  have hpow (n : ℕ) : Tendsto (fun x => x^n*h x) atTop (𝓝 0) := by
    have hv := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).mul he).div
      (hs.pow 2) (by norm_num)
    norm_num at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hp := sinh_pos_iff.mpr hx
    simp only [Pi.div_apply]
    unfold h
    field_simp
  simpa only [zero_mul, zero_div, mul_zero, add_zero] using
    (((hpow 3).mul hq).div_const 3).add ((hpow 2).const_mul (1/2+k))

theorem xc_ge {x : ℝ} (hx : 0 < x) : 1 ≤ x*c x := by
  let f := fun t : ℝ => t * cosh t - sinh t
  have hd (t : ℝ) : HasDerivAt f (t*sinh t) t := by
    convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    exact mul_nonneg ht.le (sinh_nonneg_iff.mpr ht.le)
  have hh := hm self_mem_Ici (show x ∈ Ici 0 from hx.le) hx.le
  simp [f] at hh
  rw [c, ← mul_div_assoc, le_div_iff₀ (sinh_pos_iff.mpr hx), one_mul]
  exact hh

theorem nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ density 0 x ∧ 0 ≤ density (-1) x := by
  have hv : x^2*h x ≤ 1 := by
    unfold h
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (sinh_pos_iff.mpr hx))]
    nlinarith [self_le_sinh_iff.mpr hx.le]
  have hh : 0 ≤ h x := by unfold h; positivity
  have hp : 0 ≤ curvature x := mul_nonneg (by positivity) (sub_nonneg.mpr hv)
  constructor
  · simpa [density] using hp
  unfold density
  nlinarith only [hp, mul_le_mul_of_nonneg_left (xc_ge hx) (mul_nonneg hx.le hh)]

private theorem local_int (k : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (density k) volume a b ∧ IntervalIntegrable mainTerm volume a b := by
  have hs : ∀ x ∈ Set.uIcc a b, 0 < sinh x := fun x hx =>
    sinh_pos_iff.mpr (ha.trans_le ((Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
  constructor
  · apply ContinuousOn.intervalIntegrable
    unfold density curvature c h
    fun_prop (disch := intro x hx; have := hs x hx; positivity)
  · apply ContinuousOn.intervalIntegrable
    unfold mainTerm
    fun_prop (disch := intro x hx; have := hs x hx; positivity)

theorem finite_cut (k : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Ioc a b, density k x) = (∫ x in Ioc a b, mainTerm x) +
      (boundary k b - boundary k a) := by
  obtain ⟨hi,hj⟩ := local_int k ha hab
  have hfg := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := boundary k) (f' := fun x => density k x - mainTerm x)
    (fun x hx => deriv_boundary k (ha.trans_le
      ((Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab] at hfg
  linarith

theorem evaluate (k : ℝ) (hk : ∀ x : ℝ, 0 < x → 0 ≤ density k x) :
    (∫ x in Ioi (0 : ℝ), density k x) =
      (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) - (5/6+k) := by
  let b := fun x : ℝ => max 1 x
  let a := fun x : ℝ => 1 / b x
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun x => le_max_right 1 x) tendsto_id
  have ha : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop hb
  have hp (x : ℝ) : 0 < a x ∧ a x ≤ b x := by
    have hu : 1 ≤ b x := le_max_left _ _
    have h := zero_lt_one.trans_le hu
    exact ⟨one_div_pos.mpr h, (div_le_iff₀ h).mpr (by nlinarith)⟩
  have hc : AECover (volume.restrict (Ioi (0:ℝ))) atTop (fun x => Ioc (a x) (b x)) :=
    (aecover_Ioi_of_Ioi ha).inter (aecover_Iic hb)
  have hd (x : ℝ) : (volume.restrict (Ioi (0:ℝ))).restrict (Ioc (a x) (b x)) =
      volume.restrict (Ioc (a x) (b x)) :=
    Measure.restrict_restrict_of_subset (fun y hy => (hp x).1.trans hy.1)
  apply hc.integral_eq_of_tendsto_of_nonneg_ae
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => hk x hx
  · intro x
    unfold IntegrableOn
    rw [hd]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hp x).2).mp
      (local_int k (hp x).1 (hp x).2).1
  · have hmain := hc.integral_tendsto_of_countably_generated Zeta.integrable_sinh_zeta
    rw [Zeta.sinh_zeta] at hmain
    have hlim := hmain.add (((boundary_top k).comp hb).sub ((boundary_zero k).comp hb))
    rw [zero_sub, ← sub_eq_add_neg] at hlim
    refine hlim.congr (fun x => ?_)
    rw [hd]
    exact (finite_cut k (hp x).1 (hp x).2).symm

/-- The two integrals computed directly, including the boundary contribution. -/
theorem information_constant :
    1 + (∫ x in Ioi (0:ℝ), curvature x) =
      (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6 ∧
    (∫ x in Ioi (0:ℝ), hazard x) = (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6 := by
  have h₁ := evaluate 0 (fun _ hx => (nonneg hx).1)
  have h₂ := evaluate (-1) (fun _ hx => (nonneg hx).2)
  have e : density 0 = curvature := by funext x; simp [density]
  rw [e] at h₁
  have he : (∫ x in Ioi (0:ℝ), hazard x) = ∫ x in Ioi (0:ℝ), density (-1) x :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hx => hazard_eq hx)
  constructor
  · rw [h₁]
    ring
  · rw [he, h₂]
    ring

assert_kernel_only deriv_boundary
assert_kernel_only finite_cut
assert_kernel_only boundary_top
assert_kernel_only boundary_zero
assert_kernel_only information_constant
end TetraStereo.Engine.RingSaddle.Fisher
end
