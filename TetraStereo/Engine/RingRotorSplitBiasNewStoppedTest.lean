import TetraStereo.Engine.RingRotorSplitBiasNewStoppedWindow

/-! # Likelihood on every stopped cylinder, including arbitrary minimum tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {S : Finset ℝ} {V : ℝ → Set ℝ} {F : Set (ℝ × ℝ)}

theorem Process.kept_law (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    (hS : ∀ u ∈ S, 0 ≤ u) (hV : ∀ u, MeasurableSet (V u)) (hF : MeasurableSet F) :
    P.law y (keptWindow S V F) =
      ((P.law x).withDensity (lowDensity x y)) (keptWindow S V F) := by
  induction S using Finset.induction_on_max generalizing F with
  | h0 =>
    have he : keptWindow ∅ V F = minRead ⁻¹' F := by ext; simp [keptWindow,window]
    rw [he,P.minRead_only hx hy hF]
  | step a S h ih =>
    simp only [Finset.forall_mem_insert] at hS
    have h' : ∀ u ∈ S, u ≤ a := fun u hu => (h u hu).le
    let E := window (insert a S) V
    let G := remaining a (V a) F
    have hE : MeasurableSet[BrownianPath.observed a] E :=
      MeasurableSpace.measurableSet_generateFrom ⟨insert a S,
        by simp only [Finset.forall_mem_insert]
           exact ⟨⟨hS.1,le_rfl⟩,fun u hu => ⟨hS.2 _ hu,h' _ hu⟩⟩,
        V,hV,rfl⟩
    have hG : MeasurableSet G := remaining_meas _ (hV _) hF
    have hd : Disjoint (beforeMin a E F) (keptWindow S V G) :=
      disjoint_left.mpr fun _ hw hh => hw.2.1.not_ge hh.2.1
    have hM := P.keptWindow_meas hS.2 hV hG
    have hu {ν : Measure BrownianPath} (hν : ∀ᵐ ω ∂ν, FirstLow ω) :
        ν (keptWindow (insert a S) V F) = ν (beforeMin a E F) + ν (keptWindow S V G) :=
      (measure_congr (hν.mono fun _ hw => hw.kept h' V F)).trans (measure_union hd hM)
    have hp := (withDensity_absolutelyContinuous (P.law x) (lowDensity x y)).ae_le (P.first_record hx)
    rw [hu (P.first_record hy),hu hp,P.before_law hS.1 hx hy hE hF,ih hS.2 hG]

theorem Process.kept_rectangle (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    {U : Set BrownianPath} (hU : MeasurableSet U) (hF : MeasurableSet F) :
    P.law y (keptPath ⁻¹' U ∩ minRead ⁻¹' F) =
      ((P.law x).withDensity (lowDensity x y)) (keptPath ⁻¹' U ∩ minRead ⁻¹' F) := by
  let Q (ν : Measure BrownianPath) := (ν.restrict (minRead ⁻¹' F)).map keptPath
  let tilted := (P.law x).withDensity (lowDensity x y)
  haveI : IsFiniteMeasure (Q (P.law y)) := by unfold Q; infer_instance
  have he (ν : Measure BrownianPath) (A) (hA : MeasurableSet A) :
      Q ν A = ν (keptPath ⁻¹' A ∩ minRead ⁻¹' F) := by
    unfold Q
    rw [Measure.map_apply P.keptPath_meas hA,Measure.restrict_apply (P.keptPath_meas hA)]
  have hw : ∀ A ∈ testFamily (Ici 0), Q (P.law y) A = Q tilted A := by
    rintro _ ⟨S,hS,V,hV,rfl⟩
    have hm : MeasurableSet (window S V) :=
      MeasurableSpace.measurableSet_generateFrom ⟨S,hS,V,hV,rfl⟩
    rw [he _ _ hm,he _ _ hm]
    exact P.kept_law hx hy hS hV hF
  rw [← he _ _ hU,← he _ _ hU]
  exact ext_on_measurableSpace_of_generate_finite _ _ hw le_rfl rfl (inter_closed _)
    (hw univ ⟨∅,by simp,fun _ => univ,fun _ => MeasurableSet.univ,by ext; simp [window]⟩) hU

assert_kernel_only Process.kept_law
assert_kernel_only Process.kept_rectangle
end TetraStereo.Engine.RingSaddle.Wiener
