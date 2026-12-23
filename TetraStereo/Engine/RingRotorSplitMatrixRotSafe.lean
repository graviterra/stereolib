import TetraStereo.Engine.RingRotorSplitMatrixRotSupply

/-! # The transition between usable prefix cells and recorded values -/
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


def clear (q : Record (Fin 2)) (z : Noise) (n : ℕ) :=
  D.safe (fun j => (q j).ofLp) z n

lemma clear_meas (n : ℕ) :
    MeasurableSet {t : Record (Fin 2) × Noise | D.clear t.1 t.2 n} := by
  unfold clear Split.Storage.Device.safe
  split
  · rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    have h : Measurable (fun t : Record (Fin 2) × Noise => t.1 n i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp
        ((measurable_pi_apply n).comp measurable_fst)
    exact (h.sub ((Split.Storage.nearest_meas _ _).comp h)).abs
  · exact measurable_snd (Split.Storage.Device.cube_meas _ n)

def onClear (I : Finset ℕ) (A : Set (Record (Fin 2))) (q : Record (Fin 2)) (z : Noise) :=
  (∀ j ∈ I, D.clear q z j) → D.report (q,z) ∈ A

lemma onClear_meas (I : Finset ℕ) {A : Set (Record (Fin 2))} (hA : MeasurableSet A) :
    MeasurableSet {t : Record (Fin 2) × Noise | D.onClear I A t.1 t.2} := by
  have hh : MeasurableSet {t : Record (Fin 2) × Noise | ∀ j ∈ I, D.clear t.1 t.2 j} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => D.clear_meas j
  simp only [onClear,imp_iff_not_or,Set.setOf_or] at hh ⊢
  exact hh.compl.union (D.report_meas hA)

theorem keep {m : ℕ} {I : Finset ℕ} (hm : I ⊆ range m)
    (hr : ∀ j ∈ I, 0 < D.radius j) {q v : Noise}
    (hd : ∀ j ∈ I, ‖unpack q j - unpack v j‖ < D.radius j / 2)
    (he : ∀ j ∉ I, unpack q j = unpack v j)
    {r : Record (Fin 2)} {A : Set (Record (Fin 2))}
    (hp : ∀ᵐ z ∂draws (Fin 2), D.report (stitch m v r,z) ∈ A) :
    ∀ᵐ z ∂draws (Fin 2), D.onClear I A (stitch m q r) z := by
  let U := fun j => (stitch m q r j).ofLp
  let V := fun j => (stitch m v r j).ofLp
  have hb (j) (hj : j ∈ I) : ‖U j - V j‖ < D.radius j / 2 := by
    simp only [U,V,stitch,if_pos (mem_range.mp (hm hj))]
    exact hd j hj
  have hh (j) (hj : j ∉ I) : U j = V j := by
    unfold U V stitch
    split
    · exact he j hj
    · rfl
  exact D.unchanged (P := fun p => (fun j => WithLp.toLp 2 (p j)) ∈ A) hr hb hh hp

assert_kernel_only keep
assert_kernel_only onClear_meas
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
