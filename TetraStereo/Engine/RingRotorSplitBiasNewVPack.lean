import TetraStereo.Engine.RingRotorSplitBiasNewVEnergy

/-! # Uniform polynomial packing without any rank hypothesis -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

variable {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}

variable [FiniteDimensional ℝ E]

def growth (d : ℕ) (R : ℝ) := (3*(128*R)^(P.κ⁻¹))^d

theorem packing (hs : ∀ i, 0 ≤ s i) {m R : ℝ} (hm : 0 < m) (hR : 1 ≤ R)
    {I : Finset E} (hI : P.packed s b m I) {x : E} (hx : ‖x‖ ≤ m)
    (hB : ∀ i ∈ I, P.work s b (x-i) ≤ R) :
    (I.card : ℝ) ≤ P.growth (Module.finrank ℝ E) R := by
  let S := {z : E | ‖z‖ < m ∧ P.work s b z < 1/16}
  have ho : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (P.work_continuous hs b) continuous_const)
  have hS : (0:E) ∈ S := by simp [S,P.work_zero,hm]
  let t := 3*(128*R)^(P.κ⁻¹)
  have hp : 0 < R := one_pos.trans_le hR
  have ht : 3 ≤ t := by
    unfold t
    exact le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow (by linarith) (inv_nonneg.mpr P.small.le))
  have ht' : 0 < t := by linarith
  apply pack_comparison I ho hS (fun z hz => hz.1) x ht'
  · intro i hi j hj z hz hz'
    by_contra h
    have h₁ := P.work_triangle hs b i j z
    linarith only [h₁,hI.2 i hi j hj h,hz.2,hz'.2]
  intro i hi z hz
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul,
      div_lt_iff₀ ht']
    have h₂ : ‖z-x‖ ≤ ‖z-i‖ + ‖i-x‖ := by
      simpa only [dist_eq_norm] using dist_triangle z i x
    linarith only [h₂,norm_sub_le i x,hx,hI.1 i hi,hz.1,mul_le_mul_of_nonneg_left ht hm.le]
  apply lt_of_le_of_lt (P.work_shrink hs b _ (inv_nonneg.mpr ht'.le)
    (inv_le_one_of_one_le₀ (by linarith)))
  rw [Real.inv_rpow ht'.le,← div_eq_inv_mul,div_lt_iff₀ (by positivity)]
  have hu : 128*R ≤ t^P.κ := by
    have hx' : (128*R)^(P.κ⁻¹) ≤ t := by
      unfold t
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    simpa only [Real.rpow_inv_rpow (by positivity : 0 ≤ 128*R) P.small.ne'] using
      Real.rpow_le_rpow (by positivity) hx' P.small.le
  have hw := P.work_triangle hs b z x i
  rw [P.work_flip s b i z,P.work_flip s b i x] at hw
  linarith only [hR,hu,hw,hz.2,hB i hi]

assert_kernel_only packing
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
