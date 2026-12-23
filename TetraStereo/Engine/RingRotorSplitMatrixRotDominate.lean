import TetraStereo.Engine.RingRotorSplitMatrixRotUniform

/-! # Finite width forces mutual incomparability of distinct projected levels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)


variable {C : ℝ} (F : Regular S C) {κ : ℝ} {s : ℕ → ℝ}
    [IsProbabilityMeasure μ] (hμ : Admits μ κ s) (G : Gate μ H L p b)
    (hs : Summable (D.osc H L)) (hw : Summable (D.width p))
include F hμ G hs hw

theorem estimate (hp : p ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Record (Fin 2) → ℝ) (m : ℕ), Measurable T ∧ ∀ x,
    ∀ᵐ w ∂bath μ, |T (D.output S x w) - L (S.u x) - D.sample H L x m w| ≤ ε := by
  obtain ⟨T,hT,he⟩ := G.correct hp
  obtain ⟨m,hm⟩ := D.uniform_tail F hs hε
  refine ⟨T,m,hT,fun x => ?_⟩
  have hg : ∀ᵐ w ∂bath μ, ∀ x r, D.Inside (S.positions x w.1) r →
      T r = L (S.u x) + ∑' j, residual H L (S.positions x w.1) r j := by
    unfold bath
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with w h x' r hr
    simpa only [residual,line,map_sub] using (h x' r (hr.weighted hw)).2
  filter_upwards [hg,D.actual hμ x] with w h h'
  rw [h x _ h',add_sub_cancel_left]
  exact hm _ _ h'

theorem dominates_iff (x y : Phase (Fin 2)) :
    D.law S μ x ≪ D.law S μ y ↔ L (S.u x) = L (S.u y) ∨ b < p := by
  refine ⟨fun ha => ?_,D.transfer G x y⟩
  by_contra! h
  obtain ⟨e,he,hgt⟩ : ∃ e : ℝ, |e| = 1 ∧ e * L (S.u y) < e * L (S.u x) := by
    rcases lt_or_gt_of_ne h.1 with hh|hh
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  let ε := (e * L (S.u x) - e * L (S.u y))/4
  obtain ⟨T,m,hT,ht⟩ := D.estimate F hμ G hs hw h.2
    (show 0 < ε from div_pos (sub_pos.mpr hgt) (by norm_num))
  let f := fun r => e * T r
  let g := fun r : ℝ => e * r
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have h₁ := ha.map hf
  rw [law,law,Measure.map_map hf (D.output_meas x),
    Measure.map_map hf (D.output_meas y)] at h₁
  have h₂ := (D.sample_transfer (H:=H) (L:=L) F hμ y x m).map hg
  rw [Measure.map_map hg (D.sample_meas F y m),Measure.map_map hg (D.sample_meas F x m)] at h₂
  haveI : IsProbabilityMeasure (bath μ) := by unfold bath; infer_instance
  have hm : ∀ᵐ w ∂bath μ, |(g ∘ D.sample H L y m) w| ≤ ∑ j ∈ range m, D.osc H L j := by
    simpa only [Function.comp_apply,g,abs_mul,he,one_mul] using
      D.sample_bound (H:=H) (L:=L) F y m (D.actual hμ y)
  have hv (z) : ∀ᵐ w ∂bath μ,
      |(f ∘ D.output S z) w - e * L (S.u z) - (g ∘ D.sample H L z m) w| ≤ ε := by
    filter_upwards [ht z] with w hw'
    simpa only [Function.comp_apply,f,g,← mul_sub,abs_mul,he,one_mul] using hw'
  have hh := Split.Storage.no_shift (bath μ)
    (hf.comp (D.output_meas x)) (hf.comp (D.output_meas y))
    (hg.comp (D.sample_meas F x m)) (hg.comp (D.sample_meas F y m)) h₁ h₂
    (a := e * L (S.u x)) (b := e * L (S.u y)) (ε := ε) hm
    ((hv x).mono fun w hw' => by linarith only [(abs_le.mp hw').1])
    ((hv y).mono fun w hw' => by linarith only [(abs_le.mp hw').2])
  unfold ε at hh
  linarith only [hh,hgt]

assert_kernel_only estimate
assert_kernel_only dominates_iff
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
