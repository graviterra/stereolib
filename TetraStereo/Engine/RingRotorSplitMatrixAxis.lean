import TetraStereo.Engine.RingRotorSplitMatrixGram
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # A one-dimensional reference trajectory controls the limiting information -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Asymptotics Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) {w : ℕ → ℝ} {c : ℝ}

lemma prefix_ratio (hw : ∀ n, 0 < w n) (h : ¬ Summable w) {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / w n) atTop (𝓝 c)) :
    Tendsto (fun N => (∑ n ∈ range N, f n) / (∑ n ∈ range N, w n)) atTop (𝓝 c) := by
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (hw n).le).mp h
  have he : (fun n => f n - c * w n) =o[atTop] w := by
    refine (isLittleO_iff_tendsto fun n hn => ((hw n).ne' hn).elim).mpr ?_
    exact (tendsto_sub_nhds_zero_iff.mpr hf).congr (fun n => by
      rw [sub_div,mul_div_cancel_right₀ _ (hw n).ne'])
  apply tendsto_sub_nhds_zero_iff.mp
  apply (he.sum_range (fun n => (hw n).le) ht).tendsto_div_nhds_zero.congr'
  filter_upwards [ht.eventually_ne_atTop 0] with n hn
  rw [sum_sub_distrib,← mul_sum,sub_div,mul_div_cancel_right₀ _ hn]

lemma reference_summable (hw : ∀ n, 0 < w n) (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / w n) atTop (𝓝 c)) :
    Summable f ↔ Summable w := by
  have he : f ~[atTop] (fun n => w n * c) := by
    rw [isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n => mul_ne_zero (hw n).ne' hc.ne')]
    have ht := hf.div_const c
    rw [div_self hc.ne'] at ht
    exact ht.congr (fun n => by simp only [Pi.div_apply,div_eq_mul_inv,mul_inv]; ring)
  exact (_root_.IsEquivalent.summable_iff_nat he).trans (summable_mul_right_iff hc.ne')

lemma mem_energy (z : E ι) :
    z ∈ Ridge.K S.row ↔ Summable (fun n => ‖S.T (n+1) z‖ ^ 2) := by
  rw [Ridge.range_iff,S.finite_cost]
  exact ⟨fun ⟨_,h⟩ => summable_of_sum_range_le (fun _ => sq_nonneg _) h,
    fun h => ⟨_,fun _ => h.sum_le_tsum _ (fun _ _ => sq_nonneg _)⟩⟩

/-- The reference amplitude has asymptotic squared size c w. Departures from
the reference line contribute only finite total energy. -/
structure Axis (a : E ι) (L : E ι →L[ℝ] ℝ) (w : ℕ → ℝ) (c : ℝ) : Prop where
  unit : L a = 1
  pos : ∀ n, 0 < w n
  constant : 0 < c
  main : Tendsto (fun n => ‖S.T (n+1) a‖^2 / w n) atTop (𝓝 c)
  rem : ∀ z, L z = 0 → Summable (fun n => ‖S.T (n+1) z‖^2)

namespace Axis
variable {S} {a : E ι} {L : E ι →L[ℝ] ℝ} (H : S.Axis a L w c)
include H

theorem kernel (z : E ι) :
    z ∈ Ridge.K S.row ↔ Summable w ∨ L z = 0 := by
  have ha : a ∈ Ridge.K S.row ↔ Summable w :=
    (S.mem_energy a).trans (reference_summable H.pos H.constant H.main)
  have hr : z - (L z) • a ∈ Ridge.K S.row :=
    (S.mem_energy _).mpr (H.rem _ (by simp [H.unit]))
  constructor
  · intro hz
    by_cases h : L z = 0
    · exact .inr h
    have hmul := (Ridge.K S.row).smul_mem (L z)⁻¹ ((Ridge.K S.row).sub_mem hz hr)
    rw [sub_sub_cancel,inv_smul_smul₀ h] at hmul
    exact .inl (ha.mp hmul)
  · rintro (hs|he)
    · have hl := (Ridge.K S.row).add_mem hr ((Ridge.K S.row).smul_mem (L z) (ha.mpr hs))
      simpa only [sub_add_cancel] using hl
    · exact (S.mem_energy _).mpr (H.rem _ he)

theorem compare (x y : Phase ι) :
    (S.law x ≪ S.law y ↔ Summable w ∨ L (S.u x) = L (S.u y)) ∧
    (S.law x ⟂ₘ S.law y ↔ ¬ Summable w ∧ L (S.u x) ≠ L (S.u y)) := by
  have he := H.kernel (S.u x - S.u y)
  rw [Ridge.range_iff,map_sub,sub_eq_zero] at he
  simpa only [he,not_or,ne_eq] using S.classification x y

theorem readout (hd : ¬ Summable w) :
    ∃ D : Record ι → ℝ, Measurable D ∧
      ∀ᵐ b ∂GaussianBound.white (ι × ℕ), ∀ x, D (S.positions x b) = L (S.u x) := by
  obtain ⟨D,hD,hr⟩ := S.universal_decoder
  refine ⟨L ∘ S.u ∘ S.sectionMap ∘ D,
    L.continuous.measurable.comp (S.measurable_u.comp (S.measurable_section.comp hD)),?_⟩
  filter_upwards [hr] with b hb x
  simp only [Function.comp_apply,hb]
  exact ((H.compare _ _).1.mp ((S.kept_iff _ _).1.mpr (S.kept_section _))).resolve_left hd

theorem recoverable :
    (∃ D : Record ι → ℝ, Measurable D ∧ ∀ x, ∀ᵐ q ∂S.law x, D q = L (S.u x)) ↔
      ¬ Summable w := by
  constructor
  · intro hr hs
    have he := ((S.recoverable_iff (L.continuous.measurable.comp S.measurable_u)).mp hr
      (S.source a) S.reference
      ((S.kept_iff _ _).1.mp ((H.compare _ _).1.mpr (.inl hs))))
    simp [Function.comp_apply,H.unit] at he
  · intro hd
    apply (S.recoverable_iff (L.continuous.measurable.comp S.measurable_u)).mpr
    exact fun x y h => ((H.compare x y).1.mp ((S.kept_iff x y).1.mpr h)).resolve_left hd

assert_kernel_only readout
assert_kernel_only recoverable
assert_kernel_only kernel
assert_kernel_only compare
end Axis
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
