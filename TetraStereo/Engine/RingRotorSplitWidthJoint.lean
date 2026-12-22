import TetraStereo.Engine.RingRotorSplitWidthExtrema

/-! # Path convergence transfers jointly to exact precision and storage -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → C(Interval,ℝ)} {Y : Ω' → C(Interval,ℝ)}
    {a b v : ℝ}

local instance : MeasurableSpace C(Interval,ℝ) := borel _
local instance : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

def extreme (f : C(Interval,ℝ)) := (peak f,peak (-f))

theorem extreme_meas : Measurable extreme :=
  (peak_cont.prodMk (peak_cont.comp continuous_neg)).measurable

def pair (v : ℝ) (F G : (n : ℕ) → Ω → Fin (n+1) → ℝ) (n : ℕ) (ω : Ω) :=
  (scaled n (F n ω) (2*level v n),scaled n (G n ω) (level v n))

theorem pair_meas {F G : (n : ℕ) → Ω → Fin (n+1) → ℝ}
    (hF : ∀ n i, Measurable fun ω => F n ω i) (hG : ∀ n i, Measurable fun ω => G n ω i)
    (v : ℝ) (n : ℕ) : Measurable (pair v F G n) := by
  exact (((Finset.measurable_fun_sum _ fun i _ => hF n i).log).div_const _).prodMk
    (((Finset.measurable_fun_sum _ fun i _ => hG n i).log).div_const _)

/-- N = n+1 observations. A functional clock limit is an input. The two
positive sums must have polynomially bounded weights at their respective
extrema. The limiting pair uses the *same* continuous sample path. -/
theorem joint {F G : (n : ℕ) → Ω → Fin (n+1) → ℝ}
    (hv : 0 < v) (hF : ∀ n i, Measurable fun ω => F n ω i)
    (hG : ∀ n i, Measurable fun ω => G n ω i)
    (hm : ∀ n, AEMeasurable (X n) μ) (hy : AEMeasurable Y ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Y, Measure.isProbabilityMeasure_map hy⟩))
    (h : ∀ n, ∀ᵐ ω ∂μ, Panel n (F n ω) (2*level v n) (budget a b n) (peak (X n ω)) ∧
       Panel n (G n ω) (level v n) (budget a b n) (peak (-X n ω))) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun n => ⟨μ.map (pair v F G n),
        Measure.isProbabilityMeasure_map (pair_meas hF hG v n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (extreme ∘ Y),
        Measure.isProbabilityMeasure_map (extreme_meas.comp_aemeasurable hy)⟩) := by
  apply Response.mapping_laws_on (G := fun n => {ω |
    Panel n (F n ω) (2*level v n) (budget a b n) (peak (X n ω)) ∧
    Panel n (G n ω) (level v n) (budget a b n) (peak (-X n ω))})
    hm hy hLaw (fun n => (pair_meas hF hG v n).aemeasurable)
    (extreme_meas.comp_aemeasurable hy) h
  filter_upwards with ω u hu w hw hx
  have hf := comparison (F := fun i => F (u i) (w i)) hu (by norm_num : (0:ℝ)<2)
    hv ((peak_cont.tendsto _).comp hx) (a := a) (b := b) (fun i => (hw i).1)
  have hg := comparison (F := fun i => G (u i) (w i)) hu one_pos
    hv ((peak_cont.tendsto _).comp hx.neg) (a := a) (b := b) (fun i => by
      rw [one_mul]
      exact (hw i).2)
  simp only [one_mul] at hg
  exact hf.prodMk_nhds hg

assert_kernel_only joint
end TetraStereo.Engine.RingSaddle.Width
