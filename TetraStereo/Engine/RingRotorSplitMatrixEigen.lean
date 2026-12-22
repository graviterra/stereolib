import TetraStereo.Engine.RingRotorSplitMatrixPower
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # The largest information eigenvalue between a directional statistic and the trace -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

open Module.End

def hAxis : Plane := WithLp.toLp 2 ![1,0]
def vAxis : Plane := WithLp.toLp 2 ![0,1]

lemma coordinate_sum (x : Plane) :
    ⟪x,hAxis⟫_ℝ^2 + ⟪x,vAxis⟫_ℝ^2 = ‖x‖^2 := by
  simp [hAxis,vAxis,PiLp.inner_apply,Fin.sum_univ_two,EuclideanSpace.norm_sq_eq]

variable (S : Model (Fin 2)) (n : ℕ)

def topInfo :=
  ⨆ x : {x : Plane // x ≠ 0}, ⟪S.information n x,x.val⟫_ℝ / ‖x.val‖^2

def traceInfo :=
  ⟪S.information n hAxis,hAxis⟫_ℝ + ⟪S.information n vAxis,vAxis⟫_ℝ

lemma rayleigh_bound (x : Plane) (hx : x ≠ 0) :
    ⟪S.information n x,x⟫_ℝ / ‖x‖^2 ≤ traceInfo S n := by
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _),traceInfo,S.cross,S.cross,S.cross,
    ← sum_add_distrib,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sq,← sq,← sq,coordinate_sum]
  have he := lagrange (S.row i) x
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) he.le

lemma rayleigh_le (x : Plane) (hx : x ≠ 0) :
    ⟪S.information n x,x⟫_ℝ / ‖x‖^2 ≤ topInfo S n := by
  unfold topInfo
  refine le_ciSup_of_le ⟨traceInfo S n,?_⟩ ⟨x,hx⟩ le_rfl
  rintro _ ⟨y,rfl⟩
  exact rayleigh_bound S n _ y.property

lemma top_le_trace : topInfo S n ≤ traceInfo S n := by
  obtain ⟨x,hx⟩ := exists_ne (0:Plane)
  haveI hne : Nonempty {x : Plane // x ≠ 0} := ⟨x,hx⟩
  exact ciSup_le fun x => rayleigh_bound S n _ x.property

theorem greatest :
    IsGreatest {t : ℝ | HasEigenvalue (S.information n) t} (topInfo S n) := by
  have hs : (S.information n).IsSymmetric := by
    intro x y
    rw [real_inner_comm (S.information n y),S.cross,S.cross]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨hs.hasEigenvalue_iSup_of_finiteDimensional,?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := HasEigenvalue.exists_hasEigenvector ht
  have he := rayleigh_le S n x hx.2
  rw [hx.apply_eq_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_pos_iff.mpr hx.2).ne')] at he
  exact he

theorem top_nonneg : 0 ≤ topInfo S n := by
  obtain ⟨x,hx⟩ := exists_ne (0:Plane)
  refine le_trans ?_ (rayleigh_le S n x hx)
  rw [S.cross]
  exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg _)

assert_kernel_only greatest
assert_kernel_only top_le_trace
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
