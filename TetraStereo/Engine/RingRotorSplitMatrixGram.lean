import TetraStereo.Engine.RingRotorSplitMatrixDecode
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The matrix resolvent along physical observation prefixes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) (x y : Phase ι) (q : Record ι)
open Filter
open scoped Topology

def panel (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ι × ℕ) :=
  Finset.univ ×ˢ Finset.range N

lemma panels (ι : Type*) [Fintype ι] : Tendsto (panel ι) atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  filter_upwards [eventually_gt_atTop (s.sup Prod.snd)] with n hn j hj
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
    ((Finset.le_sup (f := Prod.snd) hj).trans_lt hn)⟩

def information (N : ℕ) : E ι →ₗ[ℝ] E ι :=
  ∑ n ∈ Finset.range N, (LinearMap.adjoint (S.T (n+1)).toLinearMap).comp
    (S.T (n+1)).toLinearMap

lemma bilinear (v w : E ι) (n : ℕ) :
    ∑ i, ⟪S.row (i,n), v⟫_ℝ * ⟪S.row (i,n), w⟫_ℝ =
      ⟪S.T (n+1) v, S.T (n+1) w⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [S.row_dot,PiLp.smul_apply,smul_eq_mul,RCLike.inner_apply',
    conj_trivial]
  rw [mul_mul_mul_comm,← sq,← pow_mul,mul_comm (n+1) 2,pow_mul,neg_sq,one_pow,
    one_pow,one_mul]

theorem panel_normal (N : ℕ) :
    Ridge.normal S.row (panel ι N) = LinearMap.id + S.information N := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [Ridge.pairing,Ridge.form,panel,Finset.sum_product_right]
  simp only [information,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sum_apply,
    inner_add_left,sum_inner,LinearMap.comp_apply,LinearMap.adjoint_inner_left,
    ContinuousLinearMap.coe_coe,S.bilinear]

def resolvent (N : ℕ) := Ridge.inv S.row (panel ι N)

theorem resolvent_inverse (N : ℕ) :
    Function.LeftInverse (S.resolvent N) ((LinearMap.id + S.information N) : E ι →ₗ[ℝ] E ι) ∧
    Function.RightInverse (S.resolvent N) ((LinearMap.id + S.information N) : E ι →ₗ[ℝ] E ι) := by
  rw [← S.panel_normal]
  have he : Function.RightInverse (S.resolvent N) (Ridge.normal S.row (panel ι N)) :=
    fun _ => Ridge.solve _ _ _
  exact ⟨fun z => (Ridge.invertible _ _).1 (he _),he⟩

theorem resolvent_limit :
    Tendsto (fun N => (S.resolvent N : E ι → E ι)) atTop
      (𝓝 (Ridge.C S.row : E ι → E ι)) ∧
    ∀ z, z ∈ LinearMap.range (Ridge.C S.row) ↔
      ∃ B : ℝ, ∀ N, ⟪S.information N z, z⟫_ℝ ≤ B := by
  refine ⟨tendsto_pi_nhds.mpr fun z => (Ridge.limit S.row z).comp (panels ι), fun z => ?_⟩
  rw [Ridge.range_iff,S.finite_cost]
  simp only [information,LinearMap.sum_apply,sum_inner,LinearMap.comp_apply,
    LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,ContinuousLinearMap.coe_coe]

assert_kernel_only panel_normal
assert_kernel_only resolvent_inverse
assert_kernel_only resolvent_limit
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
