import TetraStereo.Engine.RingRotorSplitBiasNewRSequential

/-! # Weak convergence of continuous score paths jointly with the actual retained offsets -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRWeak : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRWeak : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {R : ℕ → Fin (marks f b d).1 → ℝ} {A : ℕ → Fin ((marks f b d).1+1) → ℝ}

def displayLaw (k : ℕ) : ProbabilityMeasure (Display k) :=
  ⟨(standard _).map limiting, Measure.isProbabilityMeasure_map limiting_meas.aemeasurable⟩

theorem panel_nonzero (k : ℕ) : ∀ᵐ y ∂standard (Fin (k+1)), ∀ i, y i ≠ 0 := by
  haveI : NoAtoms Launch.normal := ProbabilityTheory.noAtoms_gaussianReal one_ne_zero
  refine ae_all_iff.mpr fun i => ?_
  have h := (measurePreserving_eval (fun _ : Fin (k+1) => Launch.normal) i).quasiMeasurePreserving
  exact h.ae (show ∀ᵐ x ∂Launch.normal, x ≠ 0 by rw [ae_iff]; simp)

theorem Centers.joint (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (H : Centers ha S N L f b d R)
    (hA : Tendsto A atTop (𝓝 (panelSites f b d))) (hi : ∀ᶠ n in atTop, ∀ i, A n i ∈ Icc b d) :
    Tendsto (β := ProbabilityMeasure (Display (marks f b d).1))
      (fun n => ⟨(source (N n)).map (displayed (A n) (L n) (R n) ∘ actualPath ha (S n) (hn n)),
        Measure.isProbabilityMeasure_map ((displayed_meas ..).comp
          (actualPath_meas ha (S n) (hn n))).aemeasurable⟩)
      atTop (𝓝 (displayLaw _)) := by
  let p := panelSites f b d
  let E n := actual ha (S n) (hn n)
  let X n := signPanel ha (S n) (N n) p (L n)
  let G (j n : ℕ) := accurate (E n) b d p (L n) (R n) (width j) ∩
    {ω | (E n).covered (b*L n) (d*L n) (leftProbes (A n) (L n)) (rightProbes (A n) (L n)) ω}
  have hm (n) : Measurable (X n) := measurable_pi_lambda _ fun _ => (E n).measurable_Z _
  have H' := numbered_partition hd hs
  refine from_panel (ν := standard _) (G := G) hm
    (fun n => (displayed_meas ..).comp (actualPath_meas ha (S n) (hn n))) limiting_meas
    ?_ ?_ ?_ ?_
  · refine (split_limit ha hn H'.split H'.mono h hf hN).congr fun n => ?_
    exact Subtype.ext (actual_panel ha (S n) (hn n) (fun i => p i*L n)).symm
  · exact fun n _ _ hij => inter_subset_inter
      (accurate_mono (E n) (R n) (width_anti hij)) (Set.Subset.refl _)
  · intro j
    have hs' := ENNReal.tendsto_ofReal (moving_capture ha hn h hf hN hd hs hA hi)
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] at hs'
    have ht := (H.accuracy ha hn h hf hN hd hs (width_positive j)).add hs'
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _) ?_
    intro n
    simp only [G,compl_inter]
    exact measure_union_le _ _
  filter_upwards [panel_nonzero _] with y hy
  intro n hn' w hw hx
  exact sequential_display (S := S ∘ n) (N := N ∘ n) (L := L ∘ n) (R := R ∘ n)
    (A := A ∘ n) (w := w) ha (fun i => hn (n i)) (h.large.comp hn') (fun j => h.scale (n j))
    H' (probe_window hs) (fun i => (H.limit i).comp hn') (hA.comp hn')
    (hn'.eventually (moving_partition hs hA hi)) hy hx
    (fun i => (hw i).1) (fun i => (hw i).2)

assert_kernel_only Centers.joint
end TetraStereo.Engine.RingSaddle.Vary.Anchor
