import TetraStereo.Engine.RingRotorSplitArcAlternating

/-! # A likelihood characterization of minimal sufficiency on positive drifts -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock Spectrum Extrema

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ] {b x : ℝ} {ω : BrownianPath} {r : ℕ → ℝ}

def compute (b x : ℝ) (r : ℕ → ℝ) :=
  limsup (fun n => x/b * exp (-(x-b)*offsetSum r n) *
    ∏ i ∈ Finset.range n, rangeFactor x (r i) / rangeFactor b (r i)) atTop

lemma measurable_compute (b x : ℝ) : Measurable (compute b x) := by
  apply Measurable.limsup
  intro n
  have hm (y : ℝ) (i : ℕ) : Measurable (fun r : ℕ → ℝ => rangeFactor y (r i)) := by
    unfold rangeFactor
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  unfold offsetSum
  exact Measurable.mul (by fun_prop) (Finset.measurable_fun_prod _ fun i _ =>
    (hm x i).div (hm b i))

lemma computed (hs : Summable (fun r : switches ω => (r : ℝ)^2))
    (hp : Path (track atTime ω))
    (hu : ∃ K > 0, ∀ c ≥ K, Extrema.turns (track atTime ω) 0 c = switches ω ∧
      location atTime c ω = topAt atTime c ω ∧ topAt atTime c ω = c - shortfall ω)
    (hr : Good r) (he : range r = switches ω) (hb : 0 < b) (hx : 0 < x) :
    compute b x r = ratioValue ω b x := by
  obtain ⟨K,hK,h⟩ := hu
  obtain ⟨_,h₁,h₂⟩ := h (K+r 0) (le_add_of_nonneg_right (hr.1 0).le)
  have ht := offset_limit (f := track atTime ω) hp ω.start (add_pos hK (hr.1 0)) h₁ h₂
    hr (lt_add_of_pos_left _ hK) he
  have hl := (list_prod hs hr he hx).tendsto_prod_nat.div
    (list_prod hs hr he hb).tendsto_prod_nat (switchLap_pos ω _).ne'
  have hd := (((Real.continuous_exp.tendsto _).comp (ht.const_mul (-(x-b)))).const_mul (x/b)).mul hl
  simpa only [compute,ratioValue,Function.comp_def,Finset.prod_div_distrib,Pi.div_apply] using hd.limsup_eq

/-- The criterion is density factorization, with null sets allowed to depend on the
alternative drift. There is no simultaneity assumption on uncountably many versions. -/
theorem Process.sufficiency_iff (P : Process μ ℱ B) (hb : 0 < b)
    {Y : Type*} [MeasurableSpace Y] (T : (Ioi (0:ℝ) → ℝ) → Y) :
    (∀ x > 0, ∃ f : Y → ℝ, Measurable f ∧
      ∀ᵐ ω ∂P.law b, f (T (rangeCurve ω)) = P.densityAt b x ω) ↔
    ∃ g : Y → ℕ → ℝ, Measurable g ∧
      ∀ᵐ ω ∂P.law b, Good (g (T (rangeCurve ω))) ∧
        range (g (T (rangeCurve ω))) = switches ω := by
  constructor
  · intro h
    have hd (i : ℕ) : ∃ f : Y → ℝ × ℝ, Measurable f ∧
        ∀ᵐ ω ∂P.law b, f (T (rangeCurve ω)) = P.densityList b ω i := by
      obtain ⟨u,hm,hu⟩ := h _ (probe_pos i)
      obtain ⟨v,hn,hv⟩ := h _ (mul_pos zero_lt_two (probe_pos i))
      refine ⟨fun y => (u y,v y),hm.prodMk hn,?_⟩
      filter_upwards [hu,hv] with ω h₁ h₂
      exact Prod.ext h₁ h₂
    obtain ⟨g,hg,he⟩ := P.minimal hb T hd
    exact ⟨fun y => (g y).2,hg.snd,he.mono fun _ hw => hw.2⟩
  · rintro ⟨g,hg,he⟩ x hx
    refine ⟨compute b x ∘ g,(measurable_compute b x).comp hg,?_⟩
    filter_upwards [P.full_square hb,P.drift_path b,P.saturates hb,
      P.density_value hb hx,he] with ω hs hp hu hd he
    exact (computed hs hp hu he.1 he.2 hb hx).trans hd.symm

assert_kernel_only Process.sufficiency_iff
end TetraStereo.Engine.RingSaddle.Wiener
