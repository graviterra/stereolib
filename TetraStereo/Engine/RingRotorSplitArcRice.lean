import TetraStereo.Engine.RingRotorSplitArcSamples

/-!
# The Gaussian crossing integral, proved for the finite spectral model

The meshes need not be nested. All sign changes cost at least one zero.
Almost surely any finite set of distinct zeros is eventually detected.
Fatou's lemma therefore suffices even before finiteness has been proved.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Launch.FiniteShift Mesh
variable {ι : Type} [Fintype ι] (E : Experiment ι) {s t : ℝ}

def zeroCount (s t : ℝ) (w : ι ⊕ ι → ℝ) := roots (fun x => E.Z x w) s t

theorem count_ae (h : s < t) :
    E.zeroCount s t =ᵐ[standard (ι ⊕ ι)] fun w => liminf (fun n => E.flips s t n w) atTop := by
  have hn : ∀ᵐ w ∂standard (ι ⊕ ι), ∀ n i, E.Z (node s t n i) w ≠ 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => (E.crosses _).mono fun _ hw => hw.1
  filter_upwards [hn,E.crosses s] with w hw hh
  exact count_limit (E.Z_continuous w) hh.2 h hw

theorem count_meas (h : s < t) : AEMeasurable (E.zeroCount s t) (standard (ι ⊕ ι)) :=
  (Measurable.liminf (E.flips_meas s t)).aemeasurable.congr (E.count_ae h).symm

theorem rice (h : s < t) :
    ∫⁻ w, E.zeroCount s t w ∂standard (ι ⊕ ι) =
      ENNReal.ofReal (∫ x in s..t, E.pace x) := by
  have hm : Tendsto (fun n => ∫⁻ w, E.flips s t n w ∂standard (ι ⊕ ι)) atTop
      (𝓝 (ENNReal.ofReal (E.primitive s t))) := by
    simp only [E.flips_mean]
    exact ENNReal.tendsto_ofReal (E.mesh_limit h)
  apply le_antisymm
  · rw [lintegral_congr_ae (E.count_ae h)]
    exact (lintegral_liminf_le (E.flips_meas s t)).trans hm.liminf_eq.le
  · exact le_of_tendsto hm (Eventually.of_forall fun n =>
      lintegral_mono fun w => sampling_lower (E.Z_continuous w) h n)

theorem count_finite (h : s < t) :
    ∀ᵐ w ∂standard (ι ⊕ ι), E.zeroCount s t w < ⊤ :=
  ae_lt_top' (E.count_meas h) (by rw [E.rice h]; exact ENNReal.ofReal_ne_top)

assert_kernel_only rice
assert_kernel_only count_finite
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
