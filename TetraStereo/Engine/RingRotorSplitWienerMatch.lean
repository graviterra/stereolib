import TetraStereo.Engine.RingRotorSplitWienerLast

/-!
# Comparing countably many tests on the last turn and on an independent level

The test event at q must be observed at first range q. Intersecting two
such tests advances the required information to the larger of the two
levels. Finite inclusion-exclusion and continuity from below suffice.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

abbrev reference (μ : Measure Ω) := (volume.restrict (Ioc (0:ℝ) 1)).prod μ

def Match (H : Process μ ℱ B) (U : Set Ω) (V : Set (ℝ × Ω)) :=
  MeasurableSet U ∧ MeasurableSet V ∧
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ E : Set Ω, MeasurableSet[H.history q] E ∧
      U =ᵐ[μ] (after B q ∩ E : Set Ω) ∧ V = Ioc q 1 ×ˢ E

variable {H : Process μ ℱ B} {U X : Set Ω} {V Y : Set (ℝ × Ω)}

theorem Match.mass (h : Match H U V) : μ.real U = (reference μ).real V := by
  obtain ⟨_,_,q,hq,E,he,hu,rfl⟩ := h
  rw [measureReal_congr hu,H.after_mass hq he,reference,measureReal_prod_prod,
    measureReal_restrict_apply measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_left hq.1.le),
    Real.volume_real_Ioc_of_le hq.2.le]

theorem Match.inter_ordered {q r : ℝ} {E F : Set Ω}
    (hq : q ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) (ho : q ≤ r)
    (he : MeasurableSet[H.history q] E) (hf : MeasurableSet[H.history r] F)
    (hm : MeasurableSet (U ∩ X)) (hn : MeasurableSet (V ∩ Y))
    (hu : U =ᵐ[μ] (after B q ∩ E : Set Ω)) (hx : X =ᵐ[μ] (after B r ∩ F : Set Ω))
    (hv : V = Ioc q 1 ×ˢ E) (hy : Y = Ioc r 1 ×ˢ F) : Match H (U ∩ X) (V ∩ Y) := by
  refine ⟨hm,hn,r,hr,E ∩ F,(H.history_mono ho _ he).inter hf,?_,?_⟩
  · filter_upwards [H.after_iff,hu,hx] with ω hw h₁ h₂
    have hsub : ω ∈ after B r → ω ∈ after B q := by
      intro h
      obtain ⟨s,hs,ht⟩ := (hw r hr).mp h
      exact (hw q hq).mpr ⟨s,⟨ho.trans hs.1,hs.2⟩,ht⟩
    change (ω ∈ U ∧ ω ∈ X) = (ω ∈ after B r ∧ ω ∈ E ∧ ω ∈ F)
    change (ω ∈ U) = (ω ∈ after B q ∧ ω ∈ E) at h₁
    change (ω ∈ X) = (ω ∈ after B r ∧ ω ∈ F) at h₂
    rw [h₁,h₂]
    exact propext ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨hsub h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  · rw [hv,hy,prod_inter_prod,inter_eq_right.mpr (Ioc_subset_Ioc_left ho)]

theorem Match.inter (h : Match H U V) (k : Match H X Y) : Match H (U ∩ X) (V ∩ Y) := by
  obtain ⟨hu,hv,q,hq,E,he,ha,hb⟩ := h
  obtain ⟨hx,hy,r,hr,F,hf,hc,hd⟩ := k
  rcases le_total q r with ho|ho
  · exact inter_ordered hq hr ho he hf (hu.inter hx) (hv.inter hy) ha hc hb hd
  · rw [inter_comm U,inter_comm V]
    exact inter_ordered hr hq ho hf he (hx.inter hu) (hy.inter hv) hc ha hd hb

theorem Match.finite (s : Finset ℕ) (A : ℕ → Set Ω) (C : ℕ → Set (ℝ × Ω))
    (h : ∀ i, Match H (A i) (C i)) :
    μ.real (⋃ i ∈ s, A i) = (reference μ).real (⋃ i ∈ s, C i) := by
  induction s using Finset.induction_on generalizing A C with
  | empty => simp
  | @insert i s _ hi =>
    rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert]
    have ha := measureReal_union_add_inter' (μ := μ) (t := ⋃ j ∈ s, A j) (h i).1 (measure_ne_top _ _) (measure_ne_top _ _)
    have hc := measureReal_union_add_inter' (μ := reference μ) (t := ⋃ j ∈ s, C j) (h i).2.1 (measure_ne_top _ _) (measure_ne_top _ _)
    simp only [inter_iUnion] at ha hc
    have hu := hi (fun j => A i ∩ A j) (fun j => C i ∩ C j) (fun j => (h i).inter (h j))
    linarith only [ha,hc,hu,hi A C h,(h i).mass]

theorem Match.union (A : ℕ → Set Ω) (C : ℕ → Set (ℝ × Ω))
    (h : ∀ i, Match H (A i) (C i)) :
    μ (⋃ i, A i) = reference μ (⋃ i, C i) := by
  rw [measure_iUnion_eq_iSup_accumulate,measure_iUnion_eq_iSup_accumulate]
  congr 1
  funext n
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [accumulate,measureReal_def] using finite (Finset.Iic n) A C h

assert_kernel_only Match.union
end TetraStereo.Engine.RingSaddle.Wiener
