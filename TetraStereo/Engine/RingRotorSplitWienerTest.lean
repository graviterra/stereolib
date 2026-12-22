import TetraStereo.Engine.RingRotorSplitWienerBalanced

/-!
# Countable upper threshold tests preserve orientation symmetry
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

def Test (_H : Process μ ℱ B) (u : ℝ) (A : Set Ω) :=
  MeasurableSet A ∧ ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q < 1 ∧
    A =ᵐ[μ] (after B q ∩ {ω | u < time B p ω} : Set Ω)

variable {H : Process μ ℱ B} {u : ℝ} {A D : Set Ω}

theorem Test.mass (h : Test H u A) :
    (μ.restrict (finishUp B 1)).real A = (μ.restrict (finishUp B 1)ᶜ).real A := by
  obtain ⟨ha,p,q,hp,ho,hq,he⟩ := h
  rw [measureReal_restrict_apply ha,measureReal_restrict_apply ha]
  have hm : MeasurableSet[H.history p] {ω | u < time B p ω} :=
    H.time_seen _ measurableSet_Ioi
  have hb := H.after_balanced ⟨hp.trans_le ho,hq⟩ (H.history_mono ho _ hm)
    (H.propagate hp ho hm (H.time_balanced hp u))
  have eq (U : Set Ω) : (A ∩ U : Set Ω) =ᵐ[μ]
      (after B q ∩ {ω | u < time B p ω} ∩ U : Set Ω) := by
    filter_upwards [he] with ω hw
    exact congrArg (fun b => b ∧ ω ∈ U) hw
  rw [measureReal_congr (eq _),measureReal_congr (eq (finishUp B 1)ᶜ)]
  exact hb

theorem Test.inter (h : Test H u A) (k : Test H u D) : Test H u (A ∩ D) := by
  obtain ⟨ha,p,q,hp,ho,hq,he⟩ := h
  obtain ⟨hd,r,s,hr,hl,hs,hf⟩ := k
  refine ⟨ha.inter hd,min p r,max q s,lt_min hp hr,(min_le_left _ _).trans
    (ho.trans (le_max_left _ _)),max_lt hq hs,?_⟩
  filter_upwards [he,hf,H.path,H.after_iff] with ω hw hx hp' hh
  have mono {a b : ℝ} (h₁ : a ∈ Ioo (0:ℝ) 1) (h₂ : b ∈ Ioo (0:ℝ) 1) (hab : a ≤ b)
      (hw : ω ∈ after B b) : ω ∈ after B a := by
    obtain ⟨z,hz,ht⟩ := (hh b h₂).mp hw
    exact (hh a h₁).mpr ⟨z,⟨hab.trans hz.1,hz.2⟩,ht⟩
  have hv : ω ∈ after B (max q s) ↔ ω ∈ after B q ∧ ω ∈ after B s := by
    rcases le_total q s with h|h
    · rw [max_eq_right h,and_iff_right_of_imp (mono ⟨hp.trans_le ho,hq⟩ ⟨hr.trans_le hl,hs⟩ h)]
    · rw [max_eq_left h,and_iff_left_of_imp (mono ⟨hr.trans_le hl,hs⟩ ⟨hp.trans_le ho,hq⟩ h)]
  have ht : time B (min p r) ω = min (time B p ω) (time B r ω) := hp'.hit_mono.map_min
  change ((ω ∈ A) ∧ (ω ∈ D)) = (ω ∈ after B (max q s) ∧ u < time B (min p r) ω)
  change (ω ∈ A) = (ω ∈ after B q ∧ u < time B p ω) at hw
  change (ω ∈ D) = (ω ∈ after B s ∧ u < time B r ω) at hx
  rw [hw,hx,hv,ht,lt_min_iff]
  exact propext ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem Test.finite (s : Finset ℕ) (C : ℕ → Set Ω) (h : ∀ i, Test H u (C i)) :
    (μ.restrict (finishUp B 1)).real (⋃ i ∈ s, C i) =
      (μ.restrict (finishUp B 1)ᶜ).real (⋃ i ∈ s, C i) := by
  induction s using Finset.induction_on generalizing C with
  | empty => simp
  | @insert i s _ hi =>
    rw [Finset.set_biUnion_insert]
    have ha := measureReal_union_add_inter' (μ := μ.restrict (finishUp B 1))
      (t := ⋃ j ∈ s, C j) (h i).1 (measure_ne_top _ _) (measure_ne_top _ _)
    have hc := measureReal_union_add_inter' (μ := μ.restrict (finishUp B 1)ᶜ)
      (t := ⋃ j ∈ s, C j) (h i).1 (measure_ne_top _ _) (measure_ne_top _ _)
    simp only [inter_iUnion] at ha hc
    have hu := hi (fun j => C i ∩ C j) (fun j => (h i).inter (h j))
    linarith only [ha,hc,hu,hi C h,(h i).mass]

theorem Test.union (C : ℕ → Set Ω) (h : ∀ i, Test H u (C i)) :
    μ.restrict (finishUp B 1) (⋃ i, C i) = μ.restrict (finishUp B 1)ᶜ (⋃ i, C i) := by
  rw [measure_iUnion_eq_iSup_accumulate,measure_iUnion_eq_iSup_accumulate]
  congr 1
  funext n
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [accumulate,measureReal_def] using finite (Finset.Iic n) C h

assert_kernel_only Test.union
end TetraStereo.Engine.RingSaddle.Wiener
