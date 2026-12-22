import TetraStereo.Engine.RingRotorSplitBiasNewVacant

/-! # Change of the observed likelihood across a turn-free interval -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

open Extrema

theorem location_no_switch {ω : BrownianPath} (hc : 0 < c) (hd : c < d)
    (h : Extrema.Path (track atTime ω)) (hv : turns (track atTime ω) c d = ∅) :
    location atTime d ω - d = location atTime c ω - c -
      (2*(d-c))*(1-mark (track atTime ω) c) := by
  let f := track atTime ω
  have he : (∫ r in c..d, mark f r) = ∫ _ in c..d, mark f c :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => by
      have hr' : r ∈ Ioc c d := by simpa [uIoc_of_le hd.le] using hr
      apply h.unchanged hc hr'.1.le
      exact eq_empty_of_forall_notMem fun u hu =>
        (eq_empty_iff_forall_notMem.mp hv u) ⟨⟨hu.1.1,hu.1.2.trans_le hr'.2⟩,hu.2⟩)
  rw [h.integral hc hd.le, intervalIntegral.integral_const,smul_eq_mul] at he
  have hd' : location atTime d ω = high f d - d*(1-mark f d) := h.endpoint (hc.trans hd)
  have hc' : location atTime c ω = high f c - c*(1-mark f c) := h.endpoint hc
  change location atTime d ω - d = location atTime c ω - c - 2*(d-c)*(1-mark f c)
  rw [hd',hc',h.unchanged hc hd.le hv]
  linarith

def keepTerm (c d x : ℝ) (ω : BrownianPath) :=
  scaled c x ω - edge x (d-c) * (finishUp atTime c)ᶜ.indicator (scaled c x) ω

theorem Process.vacant_scaled (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (hx : 0 < x) :
    scaled d x =ᵐ[(P.law 0).restrict (vacant c d)]
      fun ω => d/c * (edge x c / edge x d) * keepTerm c d x ω := by
  have Q := P.canonical
  have hm := Q.history_sub _ _ (P.vacant_meas hc hd)
  have hp := hc.trans hd
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae Q.path,ae_restrict_of_ae Q.actual,
    ae_restrict_of_ae (Q.lap_turns hc),ae_restrict_of_ae (Q.lap_turns hp)] with ω hv hw ha hu hz
  change turnsSeen atTime c d ω = 0 at hv
  rw [ha c d hc hd,ncard_eq_zero (hw.turns_finite hc hd.le)] at hv
  have he : turns (track atTime ω) 0 d = turns (track atTime ω) 0 c := by
    rw [← turns_union _ hc.le hd.le,hv,union_empty]
  have hs : 0 < x^2/2 := by positivity
  have hl : lap (rates 0 (ranges atTime d) ω) (x^2/2) =
      lap (rates 0 (ranges atTime c) ω) (x^2/2) := by
    rw [hu _ hs,hz _ hs,he]
  have h₁ := edge_pos hx hc
  have h₂ := edge_pos hx hp
  by_cases hm : mark (track atTime ω) c = 1
  · have hn : ω ∉ (finishUp atTime c)ᶜ := not_not.mpr hm
    rw [keepTerm,indicator_of_notMem hn,mul_zero,sub_zero,scaled,scaled,
      likelihoodScale,likelihoodScale,hl,location_no_switch hc hd hw hv,hm,sub_self,mul_zero,sub_zero]
    field_simp
  have hn : ω ∈ (finishUp atTime c)ᶜ := hm
  have hm' := (mark_cases (track atTime ω) c).resolve_right hm
  rw [keepTerm,indicator_of_mem hn,scaled,scaled,likelihoodScale,likelihoodScale,hl,
    location_no_switch hc hd hw hv,hm',sub_zero,mul_one,
    show x*(location atTime c ω-c-2*(d-c)) =
      x*(location atTime c ω-c)+ -(2*x*(d-c)) by ring,exp_add]
  have he' : edge x (d-c) = 1 - exp (-(2*x*(d-c))) := rfl
  rw [he']
  field_simp
  ring

assert_kernel_only Process.vacant_scaled
end TetraStereo.Engine.RingSaddle.Wiener
