import TetraStereo.Engine.RingRotorSplitBiasNewAverage

/-! # The noisy finite-word and ideal Brownian experiments on a shared coupling -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

variable {N : ℕ} {α L : ℝ}

def means (hα : 0 < α) (L : ℝ) (q : I → Ioi (0:ℝ)) (w : Word N) :=
  fun i => single α hα L (q i) w

def finiteLaw (hα : 0 < α) (L : ℝ) (q : I → Ioi (0:ℝ)) (σ : ℝ) (ν : Measure (Word N)) :=
  addNoise I σ ∘ₘ ν.map (means hα L q)

instance finiteLaw_prob (hα : 0 < α) (L : ℝ) (q : I → Ioi (0:ℝ)) (σ : ℝ)
    (ν : Measure (Word N)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (finiteLaw hα L q σ ν) := by
  haveI : IsProbabilityMeasure (ν.map (means hα L q)) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  unfold finiteLaw
  infer_instance

def values (q : I → Ioi (0:ℝ)) (a : RangeData) := fun i => a (q i)

omit [Fintype I] in
theorem values_meas (q : I → Ioi (0:ℝ)) : Measurable (values q) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (q i)

omit [IsProbabilityMeasure μ] in
theorem idealLaw (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ) :
    addNoise I σ ∘ₘ (P.curveLaw d).map (values q) =
      (panelLaw P q σ d).map Prod.snd := by
  rw [← panel_exact]
  ext E hE
  rw [Measure.bind_apply hE (addNoise I σ).aemeasurable,
    Measure.bind_apply hE (sample q σ).aemeasurable,lintegral_map
      ((addNoise I σ).measurable_coe hE) (values_meas q)]
  rfl

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {clock : X → Word N} {path : X → BrownianPath} {D : Set X} {d : ℝ}

theorem coupled_tv (P : Process μ ℱ B) (hα : 0 < α) (hs : 0 < σ) (he : 0 ≤ ε)
    (hc : Measurable clock) (hp : Measurable path) (hlaw : ν.map path = P.law d)
    (hδ : 0 < δ) (hd : δ ≤ d) (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂ν, x ∉ D → ∀ i, |means hα L q (clock x) i -
      rangeCurve (path x) (q i)| ≤ ε)
    {E : Set (I → ℝ)} (hE : MeasurableSet E) :
    |(finiteLaw hα L q σ (ν.map clock)).real E -
      ((panelLaw P q σ δ).map Prod.snd).real E| ≤
      ν.real D + √(Fintype.card I) * ε / (2*σ) + (d-δ)/d := by
  let U := means hα L q ∘ clock
  let V := values q ∘ rangeCurve ∘ path
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  have hu : Measurable U := (measurable_of_countable _).comp hc
  have hv : Measurable V := (values_meas q).comp (hm.comp hp)
  have h₁ := blur_average hs he hu hv hD h hE
  rw [show ν.map U = (ν.map clock).map (means hα L q) from
      (Measure.map_map (measurable_of_countable _) hc).symm,
    show ν.map V = (P.curveLaw d).map (values q) from by
      unfold V Process.curveLaw
      rw [← hlaw,Measure.map_map hm hp,Measure.map_map (values_meas q) (hm.comp hp)],
    idealLaw] at h₁
  have h₂ := contraction (fun _ hm => P.tv_ratio hδ hd hm) (sample q σ) hE
  rw [panel_exact,panel_exact] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

assert_kernel_only idealLaw
assert_kernel_only coupled_tv
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
