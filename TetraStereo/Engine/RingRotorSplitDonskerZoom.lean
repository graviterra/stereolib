import TetraStereo.Engine.RingRotorSplitDonskerScale

/-! # The rescaled unit-time walk gives the entire requested finite window -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

variable {T : ℝ} {a : ℕ → ℝ}

def pin (x : ℝ) : Interval :=
  ⟨min 1 (max 0 x),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

@[fun_prop] lemma continuous_pin : Continuous pin :=
  Continuous.subtype_mk (by fun_prop) _

def resize (p : ℝ × ℝ × C(Interval,ℝ)) : C(Interval,ℝ) :=
  ⟨fun t => p.1 * p.2.2 (pin (p.2.1*t.val)),by fun_prop⟩

theorem continuous_resize : Continuous resize := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × ℝ × C(Interval,ℝ)) × Interval =>
    p.1.1 * p.1.2.2 (pin (p.1.2.1*p.2.val)))
  fun_prop

lemma pin_coe (t : Interval) : pin t.val = t := by
  apply Subtype.ext
  exact (congrArg (min (1:ℝ)) (max_eq_right t.2.1)).trans (min_eq_right t.2.2)

omit [MeasurableSpace Ω] in
lemma window_eq (X : ℕ → Ω → ℝ) (hT : 0 < T) (hv : 0 < v) (hl : 0 < L) (ω : Ω) :
    window T (halfWalk X v L ω) = resize (√(steps v T L*v)/L, T*L^2/v/steps v T L,
      fine X v (steps v T L) ω) := by
  ext t
  obtain ⟨u,hu,he⟩ := zoom_eq X hT hv hl ω t (steps v T L) (Nat.le_ceil _)
  change halfWalk X v L ω (T*t.val) = √(steps v T L*v)/L *
    fine X v (steps v T L) ω (pin (T*L^2/v/steps v T L*t.val))
  rw [← hu,pin_coe,he]

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

lemma window_limit (P : Wiener.Process ν ℱ B) (hT : 0 < T)
    {ℱ' : Filtration ℝ mΩ'}
    (Q : Wiener.Process ν ℱ' (fun t ω => B (T*t) ω / √T)) (ω : Ω') :
    window T (halfPath P ω) = resize (√T,1,unitPath Q ω) := by
  ext t
  change halfPath P ω (T*t.val) = √T * (B (T*(pin (1*t.val)).val) ω / √T)
  rw [one_mul,pin_coe,halfPath_at P _ _ (mul_nonneg hT.le t.2.1),
    mul_div_cancel₀ _ (by positivity)]

assert_kernel_only window_eq
assert_kernel_only continuous_resize
assert_kernel_only window_limit
end TetraStereo.Engine.RingSaddle.Width
