import TetraStereo.Engine.RingRotorSplitBiasNewTailWindow

/-! # Independence and stationarity of the entire future at deterministic times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

def afterPath (a : ℝ) (ω : BrownianPath) : BrownianPath where
  value u := ω.value (a+u) - ω.value a
  con := (ω.con.comp (continuous_const.add continuous_id)).sub continuous_const
  start := by simp

theorem afterPath_meas (ha : 0 ≤ a) : Measurable (afterPath a) := by
  apply measurable_generateFrom
  rintro _ ⟨S,hS,V,hV,rfl⟩
  have he : afterPath a ⁻¹' window S V =
      ⋂ u ∈ S, (fun ω => atTime (a+u) ω - atTime a ω) ⁻¹' V u := by
    ext ω; simp [window,afterPath,atTime]
  rw [he]
  exact S.measurableSet_biInter fun u hu =>
    ((visible_all _ (add_nonneg ha (hS _ hu))).sub (visible_all _ ha)) (hV u)

theorem Process.future_restrict (P : Process μ ℱ B) (ha : 0 ≤ a) (k : ℝ)
    {E : Set Ω} (hE : MeasurableSet[ℱ a] E) :
    (μ.restrict E).map (afterPath a ∘ P.pathAt k) = μ E • P.law k := by
  let f := afterPath a ∘ P.pathAt k
  have hf : Measurable f := (afterPath_meas ha).comp (P.pathAt_meas _)
  have hw : ∀ A ∈ testFamily (Ici 0), ((μ.restrict E).map f) A = (μ E • P.law k) A := by
    rintro _ ⟨S,hS,V,hV,rfl⟩
    obtain ⟨c,hc⟩ := S.finite_toSet.bddAbove
    let t := max 0 c
    have ht : 0 ≤ t := le_max_left _ _
    have hs : ∀ u ∈ S, u ∈ Icc 0 t := fun u hu =>
      ⟨hS u hu,(hc hu).trans (le_max_right _ _)⟩
    have hm : MeasurableSet (window S V) :=
      MeasurableSpace.measurableSet_generateFrom ⟨S,hS,V,hV,rfl⟩
    let A := {x : Slice | ∀ u ∈ S, x.1 u ∈ V u}
    have hA : MeasurableSet A := by
      simp only [A,setOf_forall]
      exact S.measurableSet_biInter fun u _ => ((measurable_pi_apply u).comp measurable_fst) (hV u)
    have h := congrArg (fun ν : Measure Slice => ν A) (P.tail_finite ha hE k S ht hs)
    dsimp only at h
    rw [Measure.map_apply ((sampleTimes_meas ht hs (P.tail_adapted k ha)).mono
        ((shiftedHistory ℱ a).le _) le_rfl) hA,Measure.smul_apply,
      Measure.map_apply ((sampleTimes_meas ht hs (P.drift_adapted k)).mono (ℱ.le _) le_rfl) hA] at h
    have hh (u : ℝ) (ω : Ω) : (f ω).value u = tailDrift B k a u ω := by
      simp only [f,Function.comp_apply,afterPath,pathAt,drift,tailDrift]
      ring
    have e₁ : f ⁻¹' window S V = sampleTimes (tailDrift B k a) S t ⁻¹' A := by
      ext ω
      simp +contextual [A,window,hh,sampleTimes]
    have e₂ : P.pathAt k ⁻¹' window S V = sampleTimes (drift B k) S t ⁻¹' A := by
      ext ω
      simp +contextual [A,window,pathAt,sampleTimes]
    rw [law,Measure.map_apply hf hm,Measure.smul_apply,Measure.map_apply (P.pathAt_meas _) hm,
      e₁,e₂,h]
  ext A hA
  exact ext_on_measurableSpace_of_generate_finite _ _ hw le_rfl rfl (inter_closed _)
    (hw univ ⟨∅,by simp,fun _ => univ,fun _ => MeasurableSet.univ,by ext; simp [window]⟩) hA

assert_kernel_only Process.future_restrict
end TetraStereo.Engine.RingSaddle.Wiener
