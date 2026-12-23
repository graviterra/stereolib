import TetraStereo.Engine.RingRotorSplitMatrixRotCritical

/-! # Existence of fixed-total-drift models for all prescribed axis schedules -/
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


def matrix (ρ : ℝ) (axis : ℕ → Plane) : ℕ → Plane →L[ℝ] Plane
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => ρ • (ContinuousLinearMap.id ℝ Plane) +
    (1-ρ) • ((innerSL ℝ (axis n)).smulRight (axis n))

lemma matrix_axis (n : ℕ) (v : Plane) :
    matrix ρ axis (n+1) v = squeeze ρ (axis n) v := by
  simp [matrix,squeeze,smul_smul]

lemma matrix_nonneg (hρ : 0 < ρ) (hr : ρ < 1) (n : ℕ) (v : Plane) :
    0 ≤ ⟪v,matrix ρ axis n v⟫_ℝ := by
  cases n with
  | zero => simp [matrix]
  | succ n =>
    rw [matrix_axis,squeeze,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_smul_right,real_inner_comm (axis n) v]
    nlinarith [mul_nonneg hρ.le (sq_nonneg ‖v‖),
      mul_nonneg (sub_pos.mpr hr).le (sq_nonneg ⟪axis n,v⟫_ℝ)]

variable {h : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hr : ρ < 1)
include hh hρ hr

lemma drift_exists (axis : ℕ → Plane) (n : ℕ) :
    ∃ B : Plane ≃L[ℝ] Plane, ∀ v, B.symm v = h⁻¹ • (v + matrix ρ axis n v) := by
  let M := matrix ρ axis n
  let T := h⁻¹ • (ContinuousLinearMap.id ℝ Plane + M)
  have hi : Function.Injective T.toLinearMap := by
    intro x y he
    have ht : h⁻¹ • ((x-y) + M (x-y)) = 0 :=
      (map_sub T x y).trans (sub_eq_zero.mpr he)
    have hz := (smul_eq_zero.mp ht).resolve_left (inv_ne_zero hh.ne')
    have hb := congrArg (fun v : Plane => ⟪x-y,v⟫_ℝ) hz
    simp only [inner_add_right,real_inner_self_eq_norm_sq,inner_zero_right] at hb
    have hn : ‖x-y‖ = 0 := by
      have hp : 0 ≤ ⟪x-y,M (x-y)⟫_ℝ := matrix_nonneg hρ hr n _
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv.symm,fun _ => rfl⟩

theorem realized (hα : 0 < α) (hσ : 0 < σ)
    (axis : ℕ → Plane) (hu : ∀ n, ‖axis n‖ = 1) (k : ℝ) :
    ∃ S : Model (Fin 2), S.Planar ρ α σ axis ∧
      (∀ v, S.R 0 v = v) ∧ (∀ n v, (S.B n).symm v = h⁻¹ • (v + S.R n v)) ∧
      ∀ n x, force S n x = (-k) • x := by
  choose B hB using drift_exists hh hρ hr axis
  let M := matrix ρ axis
  let V := σ • (ContinuousLinearMap.id ℝ Plane)
  have hi : Function.Injective V.toLinearMap := by
    intro x y he
    exact (smul_right_injective Plane hσ.ne') he
  let E := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv
  let S : Model (Fin 2) := {
    A := fun n => (B n).toContinuousLinearMap.comp (M n)
    B := B
    D := fun _ => α • ContinuousLinearMap.id ℝ _
    noise := fun _ => E
    before := fun _ _ => 0
    after := fun _ x => (-k) • x
    before_meas := fun _ => measurable_const
    after_meas := fun _ => by fun_prop }
  have he (n v) : S.R n v = M n v := (B n).symm_apply_apply _
  refine ⟨S,⟨hρ,hr,hα,hσ,hu,fun n v => (he _ _).trans (matrix_axis _ _),fun _ _ => rfl,
      fun _ _ => rfl⟩,fun v => he 0 v,fun n v => ?_,fun n x => ?_⟩
  · rw [he]; exact hB _ _
  · exact add_zero _

assert_kernel_only realized
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
