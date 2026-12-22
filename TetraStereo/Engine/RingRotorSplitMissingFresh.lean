import TetraStereo.Engine.RingRotorSplitMissingTransition

/-!
# Fresh noise after any deterministic time

Finite lists of future increments are handled by taking the last time out.
A cylinder argument extends independence to the entire future path.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set MeasurableSpace
namespace OU
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

variable {A C D : Type*} [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace D]
    {X : Ω → A} {Y : Ω → C} {Z : Ω → D}

theorem independent_inc (H : Process μ ℱ B) (ht : 0 ≤ t) {s : ℝ} (hs : t ≤ s)
    (hx : Measurable[ℱ t] X) : IndepFun X (fun ω => B s ω - B t ω) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hU hV
  let F := (X ⁻¹' U).indicator (fun _ => (1:ℝ))
  have hi := H.independent _ _ ht hs F (measurable_const.indicator (hx hU))
  have he : F ⁻¹' {(1:ℝ)} = X ⁻¹' U := by
    ext ω
    by_cases h : X ω ∈ U <;> simp [F,h]
  simpa only [he] using hi.measure_inter_preimage_eq_mul _ V (measurableSet_singleton (1:ℝ)) hV

variable [IsProbabilityMeasure μ]

theorem independent_more (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (h : IndepFun X Y μ) (h' : IndepFun (fun ω => (X ω,Y ω)) Z μ) :
    IndepFun X (fun ω => (Y ω,Z ω)) μ := by
  have hv : IndepFun Y Z μ := h'.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy).aemeasurable hz.aemeasurable] at h'
  rw [indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable] at hv
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable (hy.prodMk hz).aemeasurable,
    hv,← Measure.prodAssoc_prod,← h,← h',
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hx.prodMk hy).prodMk hz)]
  rfl

def fresh (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) (s : ℝ) := B (t + max s 0) ω - B t ω

omit [IsProbabilityMeasure μ] in
theorem fresh_meas (H : Process μ ℱ B) (ht : 0 ≤ t) : Measurable (fresh B t) :=
  measurable_pi_lambda _ fun s =>
    (H.meas (add_nonneg ht (le_max_right s 0))).sub (H.meas ht)

def table (B : ℝ → Ω → ℝ) (t : ℝ) (I : Finset ℝ) (ω : Ω) (i : I) :=
  fresh B t ω i

omit [IsProbabilityMeasure μ] in
theorem previous (H : Process μ ℱ B) (ht : 0 ≤ t) (a : ℝ) (I : Finset ℝ)
    (hi : ∀ i ∈ I, i < a) :
    ∃ (u : ℝ) (f : (I → ℝ) → ℝ), t ≤ u ∧ u ≤ t + max a 0 ∧ Measurable f ∧
      Measurable[ℱ u] (table B t I) ∧ ∀ ω, f (table B t I ω) = B u ω - B t ω := by
  rcases I.eq_empty_or_nonempty with rfl | hn
  · letI : MeasurableSpace Ω := ℱ t
    refine ⟨t, fun _ => 0, le_rfl, le_add_of_nonneg_right (le_max_right _ _),
      measurable_const, measurable_pi_lambda _ ?_,fun _ => (sub_self _).symm⟩
    intro i
    exact False.elim (Finset.notMem_empty _ i.property)
  let j : I := ⟨I.max' hn, I.max'_mem hn⟩
  let u := t + max j.val 0
  have hu : t ≤ u := le_add_of_nonneg_right (le_max_right _ _)
  letI : MeasurableSpace Ω := ℱ u
  refine ⟨u,fun F => F j,hu,add_le_add_right (max_le_max ?_ le_rfl) _,
    measurable_pi_apply _,measurable_pi_lambda _ ?_, fun _ => rfl⟩
  · exact (hi j.val j.property).le
  · intro i
    have hs : t + max i.val 0 ≤ u :=
      add_le_add_right (max_le_max (I.le_max' _ i.property) le_rfl) _
    letI : MeasurableSpace Ω := m
    exact ((H.adapted _ (add_nonneg ht (le_max_right i.val 0))).mono (ℱ.mono hs) le_rfl).sub
      ((H.adapted _ ht).mono (ℱ.mono hu) le_rfl)

theorem fresh_fin (H : Process μ ℱ B) (ht : 0 ≤ t) (hx : Measurable[ℱ t] X)
    (I : Finset ℝ) : IndepFun X (table B t I) μ := by
  induction I using Finset.induction_on_max with
  | h0 =>
    have he : table B t ∅ = (fun _ => 0) := by
      funext ω i
      exact False.elim (Finset.notMem_empty _ i.property)
    rw [he]
    exact indepFun_const_right _ _
  | step a I hi ih =>
    obtain ⟨u,f,hu,hv,hf,hy,he⟩ := previous H ht a I hi
    have hs := ht.trans hu
    have hz := independent_inc H hs hv ((hx.mono (ℱ.mono hu) le_rfl).prodMk hy)
    have h := independent_more (hx.mono (ℱ.le _) le_rfl) (hy.mono (ℱ.le _) le_rfl)
      ((H.meas (hs.trans hv)).sub (H.meas hs)) ih hz
    let g := fun (p : (I → ℝ) × ℝ) (i : (insert a I : Finset ℝ)) =>
      if hi : i.val ∈ I then p.1 ⟨i.val,hi⟩ else f p.1 + p.2
    have hg : Measurable g := by
      apply measurable_pi_lambda
      intro i
      by_cases h : i.val ∈ I
      · simp only [g,dif_pos h]; fun_prop
      · simp only [g,dif_neg h]; fun_prop
    convert h.comp measurable_id hg using 1
    funext ω i
    simp only [Function.comp_apply,g]
    split
    · rfl
    · next hni =>
      have hia := (Finset.mem_insert.mp i.property).resolve_right hni
      rw [he,table,fresh,hia]
      ring

theorem fresh_independent (H : Process μ ℱ B) (ht : 0 ≤ t) (hx : Measurable[ℱ t] X) :
    IndepFun X (fresh B t) μ := by
  let p := {s : Set Ω | ∃ U ∈ measurableCylinders (fun _ : ℝ => ℝ),
      fresh B t ⁻¹' U = s}
  have hπ : IsPiSystem p := IsPiSystem.comap isPiSystem_measurableCylinders _
  have hp : MeasurableSpace.comap (fresh B t) inferInstance = MeasurableSpace.generateFrom p := by
    rw [generateFrom_measurableCylinders.symm, MeasurableSpace.comap_generateFrom]
    rfl
  refine IndepSets.indep (hx.mono (ℱ.le _) le_rfl).comap_le (fresh_meas H ht).comap_le
    (@isPiSystem_measurableSet Ω (MeasurableSpace.comap X inferInstance)) hπ (@MeasurableSpace.generateFrom_measurableSet Ω (MeasurableSpace.comap X inferInstance)).symm hp ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨U,hU,rfl⟩ ⟨V,hV,rfl⟩
  obtain ⟨I,T,hT,rfl⟩ := (mem_measurableCylinders _).mp hV
  exact (fresh_fin H ht hx I).measure_inter_preimage_eq_mul U T hU hT

assert_kernel_only fresh_independent
end OU
end TetraStereo.Engine.RingSaddle.Missing
