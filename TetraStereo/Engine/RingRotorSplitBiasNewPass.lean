import TetraStereo.Engine.RingRotorSplitBiasNewTilt

/-! # Extending bounded time predictions to every event of the whole curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}
    {F G : ℕ → BrownianPath → ℝ} {f g : BrownianPath → ℝ}

theorem Process.switch_limit (P : Process μ ℱ B)
    (hm : ∀ n, Measurable[switchData atTime (horizon n)] (G n))
    (hl : ∀ᵐ ω ∂P.law x, Tendsto (fun n => G n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[entireCurve] g (P.law x) := by
  let S := {ω : BrownianPath | Extrema.Path (track atTime ω)}
  let i : S → BrownianPath := Subtype.val
  have hh (n : ℕ) : ∃ v : BrownianPath → ℝ, Measurable[entireCurve] v ∧ G n ∘ i = v ∘ i := by
    have he := trace_eq (B := atTime) (G := S) (fun _ hw => hw) (fun ω => ω.start) (horizon_pos n)
    have ht : StronglyMeasurable[MeasurableSpace.comap i (switchData atTime (horizon n))]
        (G n ∘ i) := (hm n).stronglyMeasurable.comp_measurable (comap_measurable i)
    rw [show MeasurableSpace.comap i _ = _ from he.symm] at ht
    have hv : ∃ v : BrownianPath → ℝ, StronglyMeasurable[curveData atTime (horizon n)] v ∧
        G n ∘ i = v ∘ i := by
      letI := curveData atTime (horizon n)
      exact ht.exists_eq_measurable_comp
    obtain ⟨v,hv,h⟩ := hv
    exact ⟨v,hv.measurable.mono (fun _ hA =>
      MeasurableSpace.measurableSet_generateFrom ⟨_,horizon_pos n,hA⟩) le_rfl,h⟩
  choose v hv he using hh
  have hv' : Measurable[entireCurve] (fun ω => limsup (fun n => v n ω) atTop) :=
    Measurable.limsup hv
  refine ⟨_,hv'.stronglyMeasurable,?_⟩
  filter_upwards [P.drift_path x,hl] with ω hw hh'
  exact (hh'.congr' (Eventually.of_forall (fun n => congrFun (he n) ⟨ω,hw⟩))).limsup_eq.symm

private theorem bounded_limit_int {U : ℕ → Ω → ℝ} {u : Ω → ℝ}
    (hm : ∀ n, Measurable (U n)) (hb : ∀ n, ∀ᵐ ω ∂μ, ‖U n ω‖ ≤ 1)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (u ω))) : Integrable u μ := by
  refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hm n).aestronglyMeasurable) hl) 1 ?_
  filter_upwards [hl,ae_all_iff.mpr hb] with ω hw he
  exact le_of_tendsto hw.norm (Eventually.of_forall he)

private theorem bounded_limit_set {U : ℕ → Ω → ℝ} {u : Ω → ℝ}
    (hm : ∀ n, Measurable (U n)) (hb : ∀ n, ∀ᵐ ω ∂μ, ‖U n ω‖ ≤ 1)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (u ω))) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, U n ω ∂μ) atTop (𝓝 (∫ ω in A, u ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_restrict_of_ae (hb n)) (ae_restrict_of_ae hl)

theorem Process.pass_prediction (P : Process μ ℱ B)
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n, ∀ᵐ ω ∂P.law x, ‖F n ω‖ ≤ 1)
    (hl : ∀ᵐ ω ∂P.law x, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hn : ∀ n, Measurable[switchData atTime (horizon n)] (G n))
    (hd : ∀ n, ∀ᵐ ω ∂P.law x, ‖G n ω‖ ≤ 1)
    (ht : ∀ᵐ ω ∂P.law x, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)))
    (he : ∀ n A, MeasurableSet[P.windows n] A →
      (∫ ω in A, F n ω ∂P.law x) = ∫ ω in A, G n ω ∂P.law x) :
    (P.law x)[f | entireCurve] =ᵐ[P.law x] g := by
  have hn' (n) := (hn n).mono (P.canonical.data_restart (horizon_pos n)).sub le_rfl
  have hf := bounded_limit_int hm hb hl
  have hg := bounded_limit_int hn' hd ht
  have hh : ∀ E ∈ boundedCurves, (∫ ω in E, g ω ∂P.law x) = ∫ ω in E, f ω ∂P.law x := by
    rintro E ⟨c,_,hE⟩
    refine tendsto_nhds_unique ((bounded_limit_set hn' hd ht E).congr' ?_)
      (bounded_limit_set hm hb hl E)
    filter_upwards [horizon_limit.eventually (eventually_ge_atTop c)] with n hn
    exact (he n E (window_sub hn _ hE)).symm
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq P.whole_sub hf
    (fun _ _ _ => hg.integrableOn) ?_ (P.switch_limit hn ht)
  intro A hA _
  refine MeasurableSpace.induction_on_inter (C := fun E _ =>
    (∫ ω in E, g ω ∂P.law x) = ∫ ω in E, f ω ∂P.law x)
    (show entireCurve = _ from rfl) boundedCurves_ring.isSetSemiring.isPiSystem
    (by simp) hh ?_ ?_ A hA
  · intro E he' hh'
    have hu := hh univ ⟨1,one_pos,by simp⟩
    rw [setIntegral_univ,setIntegral_univ,← integral_add_compl (P.whole_sub _ he') hg,
      ← integral_add_compl (P.whole_sub _ he') hf,hh'] at hu
    exact add_left_cancel hu
  · intro a ha hm' h
    have hv i := P.whole_sub _ (hm' i)
    rw [integral_iUnion hv ha hg.integrableOn,integral_iUnion hv ha hf.integrableOn]
    exact tsum_congr h

assert_kernel_only Process.pass_prediction
end TetraStereo.Engine.RingSaddle.Wiener
