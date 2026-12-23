import TetraStereo.Engine.RingRotorSplitMatrixRotThreshold
import TetraStereo.Engine.RingRotorSplitStorageAlign

/-! # A nonsingular translation of one Cartesian row realizes a prescribed level shift -/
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

open Split.Storage.Device (Admissible adjust_rows draws)
open Split.Storage (bilip unpack)
variable {C : ℝ} (F : Regular S C)


include J F

theorem slide (n : ℕ) (t : ℝ) :
    ∃ f : Lab → Lab, Admissible (white (Fin 2)) Set.univ f ∧ ∀ x,
      line H L n (WithLp.toLp 2 x) - line H L n (WithLp.toLp 2 (f x)) = t ∧
      ‖x - f x‖ ≤ C * (|t| * ‖S.P (n+1) a‖) := by
  have hl := raw_lip F n
  have ha := raw_anti F n
  have ho := raw_onto F n
  let e := Equiv.ofBijective (raw S n) ⟨ha.injective,ho⟩
  let g := e.symm
  have hr : Function.RightInverse g (raw S n) := e.apply_symm_apply
  have hg := ha.to_rightInverse hr
  have hi := hl.to_rightInverse hr
  let d := -(liftAt S a n t).ofLp
  let f := fun x => g (d + raw S n x)
  have hz := (white_volume.push hl.continuous.measurable).via (bilip hl ha ho)
  have ht : (volume : Measure Lab).map (fun x => d+x) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  have hx := hg.continuous.measurable.comp (measurable_const_add d)
  have hu : (volume : Measure Lab).map (g ∘ (d+·)) ≪ white (Fin 2) := by
    rw [← Measure.map_map hg.continuous.measurable (measurable_const_add d),ht]
    exact (bilip hg hi e.symm.surjective).1.trans white_volume.2
  refine ⟨f,⟨MeasurableSet.univ,hx.comp hl.continuous.measurable,?_⟩,?_⟩
  · intro P hp
    have hy := ae_of_ae_map hx.aemeasurable (hp.filter_mono hu.ae_le)
    exact (ae_of_ae_map hl.continuous.measurable.aemeasurable (hy.filter_mono hz.1.ae_le)).mono
      fun x h _ => h
  · intro x
    have he : raw S n x - raw S n (f x) = (liftAt S a n t).ofLp := by
      unfold f
      rw [hr _]
      unfold d
      abel
    have hv : S.cell n (WithLp.toLp 2 x) - S.cell n (WithLp.toLp 2 (f x)) = liftAt S a n t :=
      congrArg (WithLp.toLp 2) he
    constructor
    · rw [line,line,← map_sub,hv,liftAt_proj J]
    · refine (cartesian (WithLp.toLp 2 x) (WithLp.toLp 2 (f x))).1.trans
        ((F.lower n _ _).trans_eq ?_)
      rw [hv,liftAt_norm]

assert_kernel_only slide
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
