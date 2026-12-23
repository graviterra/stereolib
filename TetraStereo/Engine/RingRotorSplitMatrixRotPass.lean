import TetraStereo.Engine.RingRotorSplitMatrixRotSafe

/-! # Transferring conull report events through a finite set of safe times -/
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


variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ]
    (hμ : Admits μ κ s) (G : Gate μ H L p b)
include J F hμ G

theorem pass (x y : Phase (Fin 2)) {I : Finset ℕ}
    (hI : 2*C*|L (S.u y)-L (S.u x)| < ∑ j ∈ I, D.stock S a j)
    (hr : ∀ j ∈ I, 0 < D.radius j)
    {A : Set (Record (Fin 2))} (hA : MeasurableSet A)
    (hp : ∀ᵐ r ∂D.law S μ y, r ∈ A) :
    ∀ᵐ t ∂bath μ, D.onClear I A (S.positions x t.1) t.2 := by
  let m := I.sup id + 1
  have hm : I ⊆ range m := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  apply (local_ae hμ x m (D.onClear I A) (D.onClear_meas I hA)).mpr
  have hy := (D.law_ae hμ y m hA).mp hp
  filter_upwards [align J D F x y hm hI hr hy] with q hq
  obtain ⟨v,hv,he,ht,hu⟩ := hq
  have hs := G.restart m _ _ (.inl he)
  filter_upwards [hv.filter_mono hs.ae_le] with r hh
  exact D.keep hm hr ht hu hh

assert_kernel_only pass
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
