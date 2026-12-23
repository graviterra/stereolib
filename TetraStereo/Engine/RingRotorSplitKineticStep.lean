import TetraStereo.Engine.RingRotorSplitKineticStream

/-! # Pathwise equality of every sampled Langevin step and its two-noise recurrence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

def machine (ht : 0 < t) : Scheme where
  a := exp (-t)
  σ := noiseV t
  b _ := shear t
  f _ _ := 0
  g _ _ := 0
  σpos := hv ht
  bpos _ := hc ht
  fmeas _ := measurable_const
  gmeas _ := measurable_const

def extra (t : ℝ) := (noiseQ t / (shear t * noiseV t))^2
def grid (t : ℝ) (_ : ℕ) := ((1:ℝ),extra t)

theorem extra_pos (ht : 0 < t) : 0 < extra t :=
  pow_pos (div_pos (hq ht) (mul_pos (hc ht) (hv ht))) _

theorem unscale_extra (ht : 0 < t) :
    shear t * noiseV t * √(extra t) = noiseQ t := by
  have hh := mul_pos (hc ht) (hv ht)
  rw [extra,sqrt_sq (div_pos (hq ht) hh).le,mul_div_cancel₀ _ hh.ne']

def advance (t : ℝ) (x z : Initial) : Initial :=
  let v := exp (-t)*x.2 + noiseV t*z.1
  (x.1 + 1*shear t*x.2 + shear t*v + shear t*noiseV t*√(extra t)*z.2,v)

theorem advance_eq (ht : 0 < t) (x z : Initial) :
    advance t x (scale t z) = recoverState x t z := by
  have hv' := hv ht
  have hq' := hq ht
  rcases z with ⟨a,b⟩
  simp only [advance,scale,Prod.map_apply,recoverState,unscale_extra ht,
    mul_inv_cancel_left₀ hv'.ne',mul_inv_cancel_left₀ hq'.ne']
  ext <;> ring

def state (B : ℝ → Ω → ℝ) (x : Initial) (t : ℝ) (ω : Ω) (j : ℕ) :=
  endpoint B x (j*t) ω

omit [IsProbabilityMeasure μ] in
theorem state_step (H : Wiener.Process μ ℱ B) (ht : 0 < t) (x : Initial) (ω : Ω) (j : ℕ) :
    state B x t ω (j+1) =
      advance t (state B x t ω j) (white B t ω j) := by
  simp only [white,advance_eq ht,state,Nat.cast_add,Nat.cast_one,add_one_mul,
    block,recoverState_eq,endpoint]
  exact flow_restart (H.continuous ω) x (by positivity) ht.le

assert_kernel_only state_step
end TetraStereo.Engine.RingSaddle.Kinetic
