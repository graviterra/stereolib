import TetraStereo.Engine.RingRotorSplitBiasNewPath

/-! # Constant drift on the full observed sigma field at a fixed time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath
variable [IsProbabilityMeasure μ]

theorem Process.gaussian_window (P : Process μ ℱ B) (ht : 0 ≤ t)
    {S : Finset ℝ} (hS : ∀ u ∈ S, u ∈ Icc 0 t) {V : ℝ → Set ℝ}
    (hV : ∀ u, MeasurableSet (V u)) (k : ℝ) :
    P.law k (window S V) = ((weighted B k t μ).map (P.pathAt 0)) (window S V) := by
  have hw : MeasurableSet (window S V) :=
    MeasurableSpace.measurableSet_generateFrom ⟨S,fun u hu => (hS u hu).1,V,hV,rfl⟩
  let A := {x : Slice | ∀ u ∈ S, x.1 u ∈ V u}
  have hA : MeasurableSet A := by
    simp only [A,setOf_forall]
    exact S.measurableSet_biInter fun u _ => ((measurable_pi_apply u).comp measurable_fst) (hV u)
  have h := congrArg (fun ν : Measure Slice => ν A) (P.drift_finite S ht hS k)
  dsimp only at h
  rw [Measure.map_apply ((sampleTimes_meas ht hS (P.drift_adapted k)).mono (ℱ.le _) le_rfl) hA,
    Measure.map_apply ((sampleTimes_meas ht hS P.adapted).mono (ℱ.le _) le_rfl) hA] at h
  have e₁ : P.pathAt k ⁻¹' window S V = sampleTimes (drift B k) S t ⁻¹' A := by
    ext ω
    simp +contextual [A,window,pathAt,sampleTimes]
  have e₂ : P.pathAt 0 ⁻¹' window S V = sampleTimes B S t ⁻¹' A := by
    ext ω
    simp +contextual [A,window,pathAt,sampleTimes,drift]
  rw [law,Measure.map_apply (P.pathAt_meas _) hw,Measure.map_apply (P.pathAt_meas _) hw,
    e₁,e₂,h]

theorem Process.gaussian_time (P : Process μ ℱ B) (ht : 0 ≤ t)
    {A : Set BrownianPath} (hA : MeasurableSet[BrownianPath.observed t] A) (k : ℝ) :
    P.law k A = weighted atTime k t (P.law 0) A := by
  have hm := (measurable_density k t).comp (visible_all _ ht)
  have he : weighted atTime k t (P.law 0) = (weighted B k t μ).map (P.pathAt 0) := by
    unfold weighted law
    have h := density_map μ (P.pathAt_meas 0) hm
    simpa [Function.comp_def,atTime,pathAt,drift] using h.symm
  rw [he]
  have h : ∀ E ∈ testFamily (Icc 0 t), P.law k E =
      (weighted B k t μ).map (P.pathAt 0) E := by
    rintro _ ⟨S,hS,V,hV,rfl⟩
    exact P.gaussian_window ht hS hV k
  exact ext_on_measurableSpace_of_generate_finite _ _ h (BrownianPath.observed.le t) rfl
    (inter_closed _) (h univ ⟨∅,by simp,fun _ => univ,
      fun _ => MeasurableSet.univ,by ext; simp [window]⟩) hA

theorem Process.drift_time (P : Process μ ℱ B) (ht : 0 ≤ t)
    {A : Set BrownianPath} (hA : MeasurableSet[BrownianPath.observed t] A) (k : ℝ) :
    P.law k A = ENNReal.ofReal (∫ x in A, weight atTime k t x ∂P.law 0) := by
  rw [P.gaussian_time ht hA,weighted,withDensity_apply']
  exact (ofReal_integral_eq_lintegral_ofReal
    ((P.canonical.weight_fair k).integrable _ ht).integrableOn
      (Eventually.of_forall fun _ => (exp_pos _).le)).symm

assert_kernel_only Process.drift_time
end TetraStereo.Engine.RingSaddle.Wiener
