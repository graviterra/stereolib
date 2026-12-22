import TetraStereo.Engine.RingRotorSplitLaunchNewGaussian
import TetraStereo.Engine.RingRotorSplitSpectralCrossings
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
# Gaussian angular increments without a polar coordinate assumption

A pair of projections is identified by the laws of all linear
combinations. This works also for correlation one or minus one.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Real MeasureTheory ProbabilityTheory Set Filter Launch

abbrev plane : Measure (ℝ × ℝ) := normal.prod normal

def ray (t : ℝ) (z : ℝ × ℝ) := cos t * z.1 + sin t * z.2

@[fun_prop] lemma measurable_ray (t : ℝ) : Measurable (ray t) := by unfold ray; fun_prop

theorem line (a b : ℝ) :
    plane.map (fun z => a*z.1 + b*z.2) = gaussianReal 0 (a^2+b^2).toNNReal := by
  simpa using gaussian_combine (μ := normal) (ν := normal) (s := id) (t := id)
    (i := 1) (j := 1) measurable_id measurable_id zero_le_one zero_le_one
    (by simp [normal]) (by simp [normal]) a b

theorem ray_law (t : ℝ) : plane.map (ray t) = normal := by
  unfold ray
  rw [line, cos_sq_add_sin_sq]; simp [normal]

theorem nonzero (t : ℝ) : ∀ᵐ z ∂plane, ray t z ≠ 0 := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have h : plane ((ray t) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (measurable_ray t) (measurableSet_singleton _), ray_law]
    exact measure_singleton _
  rw [ae_iff]
  simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using h

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ}

/-- A centered unit normal pair with correlation r specified by projections. -/
def PairLaw (μ : Measure Ω) (X Y : Ω → ℝ) (r : ℝ) :=
  ∀ a b : ℝ, μ.map (fun w => a*X w + b*Y w) =
    gaussianReal 0 (a^2+b^2+2*a*b*r).toNNReal

theorem rays (s t : ℝ) : PairLaw plane (ray s) (ray t) (cos (t-s)) := by
  intro a b
  have h : (fun z => a*ray s z + b*ray t z) =
      fun z : ℝ × ℝ => (a*cos s+b*cos t)*z.1 + (a*sin s+b*sin t)*z.2 := by
    funext z; unfold ray; ring
  rw [h, line, cos_sub]
  congr 2
  linear_combination a^2 * cos_sq_add_sin_sq s + b^2 * cos_sq_add_sin_sq t

theorem PairLaw.identify {s t : ℝ} (h : PairLaw μ X Y (cos (t-s)))
    (hx : Measurable X) (hy : Measurable Y) :
    μ.map (fun w => (X w,Y w)) = plane.map (fun z => (ray s z, ray t z)) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (hx.prodMk hy),
    Measure.map_map L.continuous.measurable ((measurable_ray s).prodMk (measurable_ray t))]
  have hL (x y : ℝ) : L (x,y) = L (1,0)*x + L (0,1)*y := by
    have he : (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by ext <;> simp
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]
  have he (Z : Ω → ℝ) (W : Ω → ℝ) : L ∘ (fun w => (Z w,W w)) =
      fun w => L (1,0)*Z w + L (0,1)*W w := funext fun w => hL _ _
  have hf : L ∘ (fun z => (ray s z,ray t z)) =
      fun z => L (1,0)*ray s z + L (0,1)*ray t z := funext fun z => hL _ _
  rw [he, hf, h _ _, rays s t _ _]

def flip (s t : ℝ) := {z | ray s z * ray t z < 0}

def risk (t : ℝ) := plane.real (flip 0 t)

lemma meas_flip (s t : ℝ) : MeasurableSet (flip s t) :=
  measurableSet_lt ((measurable_ray s).mul (measurable_ray t)) measurable_const

theorem PairLaw.event {t : ℝ} (h : PairLaw μ X Y (cos t))
    (hx : Measurable X) (hy : Measurable Y) :
    μ.real {w | X w * Y w < 0} = risk t := by
  let A := {p : ℝ × ℝ | p.1 * p.2 < 0}
  have hm : MeasurableSet A := measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  have he : PairLaw μ X Y (cos (t-0)) := by simpa
  have eq := congrArg (fun ν : Measure (ℝ × ℝ) => ν.real A) (he.identify hx hy)
  simp only [map_measureReal_apply (hx.prodMk hy) hm,
    map_measureReal_apply ((measurable_ray 0).prodMk (measurable_ray t)) hm] at eq
  exact eq

theorem increment (s t : ℝ) : plane.real (flip s t) = risk (t-s) :=
  (rays s t).event (measurable_ray s) (measurable_ray t)

assert_kernel_only ray_law
assert_kernel_only PairLaw.identify
assert_kernel_only increment
end TetraStereo.Engine.RingSaddle.Spectral.Arc
