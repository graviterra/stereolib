import TetraStereo.Engine.RingRotorSplitMatrixRotFresh

/-! # A fresh independent full-support model for any single position -/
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

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ] (hμ : Admits μ κ s)
include hμ

theorem fresh (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) (P : Noise → Prop)
    (hm : MeasurableSet {w | P w}) :
    (∀ᵐ w ∂μ, P w) ↔
    ∀ᵐ v ∂white (Fin 2), ∀ᵐ w ∂μ, P (forceOne S x n w v) := by
  let T := fun (w : Noise) (v : Lab) => poke S n (WithLp.toLp 2 v) + w
  have ht : Measurable (Function.uncurry T) := by
    refine measurable_pi_lambda _ fun j => ?_
    simp only [T,Function.uncurry,poke,Pi.add_apply]
    split
    · have hh := (S.noise n).symm.continuous.measurable.comp
        ((S.B n).symm.continuous.measurable.comp
        ((WithLp.measurable_toLp 2 Lab).comp (show Measurable (fun t : Noise × Lab => t.2) from measurable_snd)))
      exact ((EuclideanSpace.proj j.1).continuous.measurable.comp hh).add
        ((measurable_pi_apply j).comp measurable_fst)
    · fun_prop
  have h₁ (v : Lab) : (∀ᵐ w ∂μ, P w) ↔ ∀ᵐ w ∂μ, P (T w v) := by
    rw [← ae_map_iff (show Measurable (fun w => T w v) by exact ht.comp (measurable_id.prodMk measurable_const)).aemeasurable hm]
    have he := poke_class hμ S n (WithLp.toLp 2 v)
    exact ⟨fun h => h.filter_mono he.1.ae_le,fun h => h.filter_mono he.2.ae_le⟩
  have h₂ (w : Noise) : (∀ᵐ v ∂white (Fin 2), P (T w v)) ↔
      ∀ᵐ v ∂white (Fin 2), P (forceOne S x n w v) := by
    let d := -(S.positions x w n).ofLp
    have he : ∀ v, forceOne S x n w v = T w (d+v) := by
      intro v
      unfold forceOne T d
      rw [sub_eq_neg_add]
      rfl
    simp only [he]
    have hm' : MeasurableSet {v | P (T w v)} :=
      (ht.comp (measurable_const.prodMk measurable_id)) hm
    rw [← ae_map_iff (measurable_const_add d).aemeasurable hm']
    have hv := white_translate d
    exact ⟨fun h => h.filter_mono hv.1.ae_le,fun h => h.filter_mono hv.2.ae_le⟩
  have ha : (∀ᵐ w ∂μ, P w) ↔ ∀ᵐ v ∂white (Fin 2), ∀ᵐ w ∂μ, P (T w v) :=
    ⟨fun h => Eventually.of_forall fun v => (h₁ v).mp h,
      fun h => by obtain ⟨v,hv⟩ := h.exists; exact (h₁ v).mpr hv⟩
  refine ha.trans ?_
  rw [← Measure.ae_ae_comm (p:= fun w v => P (T w v)) (ht hm),
    ← Measure.ae_ae_comm (p:= fun w v => P (forceOne S x n w v)) ((forceOne_meas S x n) hm)]
  exact eventually_congr (Eventually.of_forall h₂)

assert_kernel_only fresh
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
