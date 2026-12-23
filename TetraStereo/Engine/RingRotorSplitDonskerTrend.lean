import TetraStereo.Engine.RingRotorSplitDonskerGlobal

/-! # A local deterministic bias shifts the whole path by a linear drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K k : ℝ} {L : ℕ → ℝ}

local instance dTrendM : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dTrendB : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

def shifted (X : ℕ → Ω → ℝ) (v k : ℝ) (L : ℕ → ℝ) (n : ℕ) (ω : Ω) (i : ℕ) :=
  X i ω + k*v/L n

def addTrend (k : ℝ) (f : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun t => k * max t 0 + f t,by fun_prop⟩

theorem addTrend_cont (k : ℝ) : Continuous (addTrend k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ,ℝ) × ℝ => k * max p.2 0 + p.1 p.2)
  fun_prop

omit [MeasurableSpace Ω] in
theorem shifted_nodes (X : ℕ → Ω → ℝ) (hv : 0 < v) (hs : ∀ n, 0 < L n) (k : ℝ) :
    Response.Interpolates (shifted X v k L)
      (fun n => addTrend k ∘ halfWalk X v (L n)) L v := by
  intro n ω i
  have he : SplitExit.walk (shifted X v k L n ω) i =
      SplitExit.walk (fun j => X j ω) i + i*(k*v/L n) := by
    induction i with
    | zero => simp [SplitExit.walk,SplitExit.word]
    | succ i ih =>
      rw [SplitExit.walk_step,SplitExit.walk_step,ih,shifted,Nat.cast_succ]
      ring
  have hl := hs n
  change k*max (i*v/L n^2) 0 + halfWalk X v (L n) ω (i*v/L n^2) = _
  rw [max_eq_left (by positivity),halfWalk_nodes X hv hs n ω i,he]
  field_simp
  ring

theorem WalkLaw.trend_limit (H : WalkLaw μ X K) (P : Wiener.Process ν ℱ B)
    (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n) (k : ℝ) :
    Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (addTrend k ∘ halfWalk X (variance (X 0) μ) (L n)),
        Measure.isProbabilityMeasure_map
          ((addTrend_cont k).measurable.comp (halfWalk_meas H.meas _ _)).aemeasurable⟩)
      atTop (𝓝 ⟨ν.map (addTrend k ∘ halfPath P), Measure.isProbabilityMeasure_map
        ((addTrend_cont k).measurable.comp (halfPath_meas P)).aemeasurable⟩) := by
  refine Response.mapping_laws (fun n =>
    (halfWalk_meas H.meas (variance (X 0) μ) (L n)).aemeasurable)
    (halfPath_meas P).aemeasurable (H.global_donsker P hl hs)
    (fun n => ((addTrend_cont k).measurable.comp
      (halfWalk_meas H.meas _ (L n))).aemeasurable)
    ((addTrend_cont k).measurable.comp (halfPath_meas P)).aemeasurable ?_
  filter_upwards with ω
  intro _ _ _ ht
  exact (addTrend_cont k).continuousAt.tendsto.comp ht

assert_kernel_only shifted_nodes
assert_kernel_only WalkLaw.trend_limit
end TetraStereo.Engine.RingSaddle.Width
