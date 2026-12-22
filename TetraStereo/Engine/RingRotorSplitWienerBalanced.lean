import TetraStereo.Engine.RingRotorSplitWienerSplit

/-!
# Propagation of orientation balance through a later-turn test
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

open Switch
variable {E : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem Process.up_known (H : Process μ ℱ B) (c : ℝ) :
    MeasurableSet[H.history c] (finishUp B c) := by
  rw [up_orientation]
  exact measurableSet_eq_fun (H.observed c) measurable_const

theorem Process.propagate (H : Process μ ℱ B) (hc : 0 < c) (hd : c ≤ d)
    (he : MeasurableSet[H.history c] E) (hb : Balanced μ B c E) :
    Balanced μ B d E := by
  have hp := H.sign_chain.parity _ _ hc hd _ (he.inter (H.up_known c))
  have hn := H.sign_chain.parity _ _ hc hd _ (he.inter (H.up_known c).compl)
  have ha := H.sign_chain.same hc hd (he.inter (H.up_known c))
  have hz := H.sign_chain.same hc hd (he.inter (H.up_known c).compl)
  have hu := measureReal_inter_add_diff (μ := μ) (s := E ∩ finishUp B d) (H.up_meas c)
  have hl := measureReal_inter_add_diff (μ := μ) (s := E ∩ (finishUp B d)ᶜ) (H.up_meas c)
  have sets :
      (E ∩ finishUp B d) ∩ finishUp B c = (E ∩ finishUp B c) ∩ (change (orientation B) c d)ᶜ ∧
      (E ∩ finishUp B d) \ finishUp B c = (E ∩ (finishUp B c)ᶜ) ∩ change (orientation B) c d ∧
      (E ∩ (finishUp B d)ᶜ) ∩ finishUp B c = (E ∩ finishUp B c) ∩ change (orientation B) c d ∧
      (E ∩ (finishUp B d)ᶜ) \ finishUp B c = (E ∩ (finishUp B c)ᶜ) ∩ (change (orientation B) c d)ᶜ := by
    refine ⟨?_,?_,?_,?_⟩ <;> ext ω <;>
      rcases Extrema.mark_cases (track B ω) c with h|h <;>
      rcases Extrema.mark_cases (track B ω) d with k|k <;>
      norm_num [finishUp,change,orientation,h,k]
  rw [sets.1,sets.2.1,ha,hn] at hu
  rw [sets.2.2.1,sets.2.2.2,hp,hz] at hl
  unfold Balanced at *
  rw [hb] at hu hl
  linarith

theorem Process.after_balanced (H : Process μ ℱ B) (hc : c ∈ Ioo (0:ℝ) 1)
    (he : MeasurableSet[H.history c] E) (hb : Balanced μ B c E) :
    Balanced μ B 1 (after B c ∩ E) := by
  have hu := H.propagate hc.1 hc.2.le he hb
  have aux (S T : Set Ω) (hs : MeasurableSet[H.history c] S)
      (ht : ∀ᵐ ω ∂μ, ω ∉ after B c → (ω ∈ S ↔ ω ∈ T)) :
      μ.real (after B c ∩ E ∩ T) + c * μ.real (E ∩ S) = μ.real (E ∩ T) := by
    have h := measureReal_inter_add_diff (μ := μ) (s := E ∩ T) (H.after_meas hc)
    have k := measureReal_inter_add_diff (μ := μ) (s := E ∩ S) (H.after_meas hc)
    have heq : ((E ∩ S) \ after B c : Set Ω) =ᵐ[μ] ((E ∩ T) \ after B c : Set Ω) := by
      filter_upwards [ht] with ω hw
      change ((ω ∈ E ∧ ω ∈ S) ∧ ω ∉ after B c) = ((ω ∈ E ∧ ω ∈ T) ∧ ω ∉ after B c)
      by_cases h' : ω ∈ after B c
      · simp [h']
      · simp [h',hw h']
    rw [inter_comm,H.after_mass hc (he.inter hs),measureReal_congr heq] at k
    rw [inter_comm,← inter_assoc] at h
    linarith
  have heq : ∀ᵐ ω ∂μ, ω ∉ after B c → (ω ∈ finishUp B c ↔ ω ∈ finishUp B 1) := by
    filter_upwards [H.path,H.after_iff] with ω hp hh
    intro hw
    have hz := hp.unchanged hc.1 hc.2.le (not_nonempty_iff_eq_empty.mp
      (mt (hh _ hc).mpr hw))
    simp [finishUp,hz]
  have h₁ := aux _ _ (H.up_known _) heq
  have h₂ := aux _ (finishUp B 1)ᶜ (H.up_known c).compl
    (heq.mono (fun _ hw hn => not_congr (hw hn)))
  unfold Balanced at *
  rw [hb] at h₁
  linarith

assert_kernel_only Process.after_balanced
end TetraStereo.Engine.RingSaddle.Wiener
