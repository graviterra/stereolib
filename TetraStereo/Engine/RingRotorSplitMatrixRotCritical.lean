import TetraStereo.Engine.RingRotorSplitMatrixRotRegular

/-! # A right-angle exchange attains the force threshold -/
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

variable {h : ℝ}
    (hh : 0 < h)
    (h₀ : ∀ v, S.R 0 v = v)
    (hB : ∀ n v, (S.B n).symm v = h⁻¹ • (v + S.R n v))


def adverse (S : Model (Fin 2)) (k : ℝ) : Model (Fin 2) where
  A := S.A
  B := S.B
  D := S.D
  noise := S.noise
  before _ _ := 0
  after _ v := (-k) • v
  before_meas _ := measurable_const
  after_meas _ := by fun_prop

theorem adverse_size (S : Model (Fin 2)) {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (x y : Plane) :
    ‖force (adverse S k) n x - force (adverse S k) n y‖ = k * ‖x-y‖ := by
  simp only [force,adverse,add_zero,← smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg hk]

include hB in
theorem cancel_exchange (n : ℕ) (v : Plane)
    (hv : S.R n v = ρ • v) (hw : S.R (n+1) v = v) :
    (adverse S ((3+ρ)/h)).cell n v = 0 := by
  change (S.B (n+1)).symm v + S.R (n+1)
    ((S.B n).symm v + (-((3+ρ)/h)) • v + 0) = 0
  rw [hB,hB,hv,hw,add_zero,map_add,map_smul,map_add,map_smul,map_smul,hw]
  rw [← one_smul ℝ v]
  simp only [← add_smul,smul_smul]
  convert zero_smul ℝ v using 2
  ring

include H hh hB in
theorem sharp_force (n : ℕ) (v : Plane) (hne : v ≠ 0)
    (hv : S.R n v = ρ • v) (hw : S.R (n+1) v = v) :
    let k := (3+ρ)/h
    (∀ j x y, ‖force (adverse S k) j x - force (adverse S k) j y‖ = k * ‖x-y‖) ∧
      ¬ ∃ C, Regular (adverse S k) C := by
  have hρ := H.positive
  intro k
  refine ⟨adverse_size S (by unfold k; positivity),?_⟩
  rintro ⟨C,hC⟩
  have hb := hC.lower n v 0
  unfold k at hb
  rw [cancel_exchange hB n v hv hw,
    cancel_exchange (ρ:=ρ) hB n 0 (by simp) (by simp)] at hb
  simp [hne] at hb

assert_kernel_only adverse_size
assert_kernel_only sharp_force
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
