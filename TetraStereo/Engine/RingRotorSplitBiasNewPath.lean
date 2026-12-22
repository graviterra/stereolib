import TetraStereo.Engine.RingRotorSplitBiasNewCylinder

/-! # A common path experiment for centered and drifted Brownian motion -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

/-- Path space for observations. Only nonnegative coordinates are observed. -/
structure BrownianPath where
  value : ℝ → ℝ
  con : Continuous value
  start : value 0 = 0

namespace BrownianPath
def atTime (u : ℝ) (f : BrownianPath) := f.value u

def window (S : Finset ℝ) (V : ℝ → Set ℝ) := {f : BrownianPath | ∀ u ∈ S, f.value u ∈ V u}

def testFamily (D : Set ℝ) : Set (Set BrownianPath) :=
  {A | ∃ S : Finset ℝ, (∀ u ∈ S, u ∈ D) ∧ ∃ V : ℝ → Set ℝ,
    (∀ u, MeasurableSet (V u)) ∧ A = window S V}

theorem inter_closed (D : Set ℝ) : IsPiSystem (testFamily D) := by
  rintro _ ⟨S,hS,V,hV,rfl⟩ _ ⟨T,hT,W,hW,rfl⟩ _
  let F := fun u => (if u ∈ S then V u else univ) ∩ (if u ∈ T then W u else univ)
  refine ⟨S ∪ T,fun u hu => (Finset.mem_union.mp hu).elim (hS u) (hT u), F, ?_,?_⟩
  · intro u
    unfold F
    split_ifs <;> exact MeasurableSet.inter (by first | apply hV | exact .univ)
      (by first | apply hW | exact .univ)
  ext f
  constructor
  · rintro ⟨hv,hw⟩ u _
    exact ⟨by split_ifs with h; exact hv u h; exact mem_univ _,
           by split_ifs with h; exact hw u h; exact mem_univ _⟩
  · intro h
    exact ⟨fun u hu => by
      simpa only [if_pos hu] using (h u (Finset.mem_union_left _ hu)).1,
      fun u hu => by simpa only [if_pos hu] using (h u (Finset.mem_union_right _ hu)).2⟩

theorem mono {D E : Set ℝ} (h : D ⊆ E) :
    MeasurableSpace.generateFrom (testFamily D) ≤ MeasurableSpace.generateFrom (testFamily E) := by
  apply MeasurableSpace.generateFrom_mono
  rintro _ ⟨S,hS,V,hV,rfl⟩
  exact ⟨S,fun u hu => h (hS u hu),V,hV,rfl⟩

instance : MeasurableSpace BrownianPath := MeasurableSpace.generateFrom (testFamily (Ici 0))

def observed : Filtration ℝ (inferInstanceAs (MeasurableSpace BrownianPath)) where
  seq u := MeasurableSpace.generateFrom (testFamily (Icc 0 u))
  mono' _ _ h := mono (Icc_subset_Icc_right h)
  le' _ := mono Icc_subset_Ici_self

theorem visible (u : ℝ) (hu : 0 ≤ u) : Measurable[observed u] (atTime u) := by
  intro V hV
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨{u},by simpa using (show u ∈ Icc 0 u from ⟨hu,le_rfl⟩),
      fun _ => V,fun _ => hV, by ext; simp [window,atTime]⟩

theorem visible_all (u : ℝ) (hu : 0 ≤ u) : Measurable (atTime u) :=
  (visible u hu).mono (observed.le _) le_rfl

end BrownianPath

open BrownianPath

def Process.pathAt (P : Process μ ℱ B) (k : ℝ) (ω : Ω) : BrownianPath where
  value t := drift B k t ω
  con := (continuous_const.mul continuous_id).add (P.continuous ω)
  start := by simp [drift,P.start]

def Process.law (P : Process μ ℱ B) (k : ℝ) : Measure BrownianPath := μ.map (P.pathAt k)

theorem Process.pathAt_meas (P : Process μ ℱ B) (k : ℝ) : Measurable (P.pathAt k) := by
  apply measurable_generateFrom
  rintro _ ⟨S,hS,V,hV,rfl⟩
  have he : P.pathAt k ⁻¹' window S V = ⋂ u ∈ S, drift B k u ⁻¹' V u := by
    ext ω; simp [window,pathAt]
  rw [he]
  exact S.measurableSet_biInter fun u hu =>
    ((P.drift_adapted k u (hS u hu)).mono (ℱ.le _) le_rfl) (hV u)

theorem Process.pathAt_seen (P : Process μ ℱ B) (k t : ℝ) :
    Measurable[ℱ t,observed t] (P.pathAt k) := by
  let F := P.pathAt k
  have had := P.drift_adapted k
  letI := ℱ t
  apply measurable_generateFrom
  rintro _ ⟨S,hS,V,hV,rfl⟩
  have he : F ⁻¹' window S V = ⋂ u ∈ S, drift B k u ⁻¹' V u := by
    ext ω; simp [window,F,pathAt]
  change MeasurableSet (F ⁻¹' window S V)
  rw [he]
  exact S.measurableSet_biInter fun u hu =>
    ((had u (hS u hu).1).mono (ℱ.mono (hS u hu).2) le_rfl) (hV u)

instance Process.law_probability [IsProbabilityMeasure μ] (P : Process μ ℱ B) (k : ℝ) :
    IsProbabilityMeasure (P.law k) := Measure.isProbabilityMeasure_map (P.pathAt_meas k).aemeasurable

theorem Process.canonical (P : Process μ ℱ B) : Process (P.law 0) observed atTime := by
  refine ⟨BrownianPath.start,visible,BrownianPath.con,?_,?_⟩
  · intro s t hs hst
    unfold law
    rw [Measure.map_map ((visible_all _ (hs.trans hst)).sub (visible_all _ hs)) (P.pathAt_meas _)]
    simpa [Function.comp_def,atTime,pathAt,drift] using P.increments _ _ hs hst
  intro s t hs hst Y hY
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro U V hU hV
  have hm := (hY.mono (observed.le _) le_rfl) hU
  have hn := ((visible_all _ (hs.trans hst)).sub (visible_all _ hs)) hV
  unfold law
  rw [Measure.map_apply (P.pathAt_meas _) (hm.inter hn),
    Measure.map_apply (P.pathAt_meas _) hm,Measure.map_apply (P.pathAt_meas _) hn,preimage_inter]
  have h := P.independent _ _ hs hst (Y ∘ P.pathAt 0) (hY.comp (P.pathAt_seen 0 s))
  simpa [preimage,atTime,pathAt,Function.comp,drift] using
    h.measure_inter_preimage_eq_mul U V hU hV

assert_kernel_only Process.canonical
end TetraStereo.Engine.RingSaddle.Wiener
