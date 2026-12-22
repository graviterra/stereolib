import TetraStereo.Engine.RingRotorSplitBiasNewHilbert

/-! # Changing the reference measure on the observed curve experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {b : ℝ} {ω : BrownianPath}


variable {c : ℝ}

theorem Process.rootDerivative_tendsto (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    ∀ᵐ v ∂P.curveLaw b, Tendsto (fun n : ℕ =>
      (P.rootReading b (x+1/((n:ℝ)+1)) v - P.rootReading b x v)/(1/((n:ℝ)+1)))
      atTop (𝓝 (P.rootDerivative b x v)) := by
  let z := fun n : ℕ => x+1/((n:ℝ)+1)
  have ht : Tendsto z atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [z] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
    · exact ne_of_gt (lt_add_of_pos_right _ (by positivity))
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  refine (ae_map_iff hm.aemeasurable (measurableSet_tendsto_fun
    (f := fun n : ℕ => fun v => (P.rootReading b (z n) v - P.rootReading b x v)/(1/((n:ℝ)+1)))
    (fun n => ((P.rootReading_meas b (z n)).sub (P.rootReading_meas b x)).div_const _)
    (P.rootDerivative_meas b x))).mpr ?_
  filter_upwards [P.full_square hb,P.rootReading_ae hb hx,P.rootDerivative_ae hb hx,
    ae_all_iff.mpr (fun n => P.rootReading_ae hb (show 0 < z n by unfold z; positivity))]
    with ω hs h₀ hd he
  rw [hd]
  have hh := (root_prime hs b hx).tendsto_slope
  rw [slope_fun_def_field] at hh
  refine (hh.comp ht).congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [he n,h₀,show z n-x = 1/((n:ℝ)+1) by unfold z; ring]

theorem Process.rootReading_change (P : Process μ ℱ B) (b : ℝ) (hc : 0 < c) (hx : 0 < x) :
    ∀ᵐ v ∂P.curveLaw b, P.rootReading b x v =
      P.rootReading b c v * P.rootReading c x v := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := P.curveLaw b) (P.curve_ac hc hx)]
    with v hv
  rw [rootReading,← hv,Pi.mul_apply,ENNReal.toReal_mul,sqrt_mul ENNReal.toReal_nonneg,mul_comm]
  rfl

theorem Process.rootDerivative_change (P : Process μ ℱ B)
    (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    ∀ᵐ v ∂P.curveLaw b, P.rootDerivative b x v =
      P.rootReading b c v * P.rootDerivative c x v := by
  filter_upwards [(P.curve_ac hc hb).ae_le (P.rootDerivative_tendsto hc hx),
    P.rootReading_change b hc hx,ae_all_iff.mpr (fun n : ℕ =>
      P.rootReading_change b hc (show 0 < x+1/((n:ℝ)+1) by positivity))]
    with v ht he hf
  apply Tendsto.limsup_eq
  refine (ht.const_mul (P.rootReading b c v)).congr fun n => ?_
  rw [hf n,he]
  ring

assert_kernel_only Process.rootReading_change
assert_kernel_only Process.rootDerivative_change
end TetraStereo.Engine.RingSaddle.Wiener
