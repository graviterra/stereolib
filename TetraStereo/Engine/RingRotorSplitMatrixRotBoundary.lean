import TetraStereo.Engine.RingRotorSplitMatrixRotLaw

/-! # Sharp power criterion for distant launches in the actual reported law -/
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


theorem width_power {r : ℝ} (hm : Power.Size (fun j => D.radius (j-1)) r) :
    Summable (D.width p) ↔ p < 2*(r-1) := by
  have h := Power.recording (p:=p) hm
  rw [← summable_nat_add_iff 1] at h
  simpa only [Nat.add_sub_cancel,width] using h

def Distant (D : Panel) (S : Model (Fin 2)) (μ : Measure Noise) (L : Plane →L[ℝ] ℝ) :=
  ∃ B : ℝ, ∀ x y : Phase (Fin 2), B < |L (S.u x)-L (S.u y)| →
    D.law S μ x ⟂ₘ D.law S μ y

variable {D}
include J

theorem Classification.distant (R : D.Classification S μ H L p b) :
    D.Distant S μ L ↔ p ≤ b ∧ Summable (D.width p) := by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨t,ht⟩ := exists_gt B
    have he : B < |L (S.u (S.source (t • a))) - L (S.u S.reference)| := by
      simpa [J.unit] using ht.trans_le (le_abs_self t)
    have h := ((R.2.2 _ _).2.mp (hB _ _ he)).2
    exact ⟨h.1,h.2.1⟩
  · rintro ⟨hp,hw⟩
    refine ⟨max 0 (D.radiusStar H L),fun x y hxy => ((R.2.2 x y).2).mpr ?_⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hxy
    exact ⟨sub_ne_zero.mp (abs_pos.mp h₁),hp,hw,h₂.le⟩

theorem Classification.powers (R : D.Classification S μ H L p b) {r : ℝ}
    (hm : Power.Size (fun j => D.radius (j-1)) r) :
    D.Distant S μ L ↔ p ≤ b ∧ p < 2*(r-1) := by
  rw [Classification.distant J R,D.width_power hm]

assert_kernel_only Classification.distant
assert_kernel_only Classification.powers
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
