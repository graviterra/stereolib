import TetraStereo.Engine.RingRotorSplitMatrixRotModel

/-! # The exact force boundary is attained by one quarter-turn, followed by rest -/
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


open Turn Real

def quarter (n : ℕ) := if n = 0 then π/2 else 0

theorem quarter_schedule (ρ : ℝ) :
    Summable (fun n => |changeAngle quarter n|^4) ∧
    Tendsto (fun n : ℕ => energy ρ (changeAngle quarter) n - 0*log n) atTop (𝓝 ((π/2)^2)) := by
  constructor
  · rw [← summable_nat_add_iff 1]
    simp [changeAngle,quarter]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [energy,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp [changeAngle,quarter]; ring
    · intro j _ hj; simp [changeAngle,quarter,hj]
  · intro i _ hi; simp [changeAngle,quarter,hi]

theorem exchange {h : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hr : ρ < 1)
    (hα : 0 < α) (hσ : 0 < σ) :
    let k := (3+ρ)/h
    ∃ S : Model (Fin 2), S.Planar ρ α σ (fun n => Turn.unit (quarter n)) ∧
      (∀ v, S.R 0 v = v) ∧ (∀ n v, (S.B n).symm v = h⁻¹ • (v + S.R n v)) ∧
      (∀ n x, force S n x = (-k) • x) ∧
      (∀ n x y, ‖force S n x - force S n y‖ = k * ‖x-y‖) ∧
      ¬ Function.Injective (S.cell 1) := by
  intro k
  obtain ⟨S,H,h₀,hB,hf⟩ := realized hh hρ hr hα hσ (fun n => Turn.unit (quarter n))
    (fun n => unit_length _) k
  have hk : 0 < k := by unfold k; positivity
  have he (v) : S.cell 1 v = (adverse S k).cell 1 v := by
    have he' : S.after 1 v + S.before 2 v = (-k) • v := hf _ _
    simp only [cell,current,adverse,R,add_zero,add_assoc,he']
  refine ⟨S,H,h₀,hB,hf,fun n x y => ?_,fun hinj => ?_⟩
  · rw [hf,hf,← smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg hk.le]
  have hv : S.R 1 (Turn.unit 0) = ρ • Turn.unit 0 := by
    rw [H.split 0,squeeze]
    have hh' : ⟪Turn.unit (quarter 0),Turn.unit 0⟫_ℝ = 0 := by
      simp [Turn.unit,quarter,PiLp.inner_apply,Fin.sum_univ_two]
    rw [hh',mul_zero,zero_smul,add_zero]
  have hw : S.R 2 (Turn.unit 0) = Turn.unit 0 := by
    rw [H.split 1,squeeze,show quarter 1 = 0 by simp [quarter],
      real_inner_self_eq_norm_sq,unit_length,one_pow,mul_one,← add_smul,
      add_sub_cancel,one_smul]
  have hz : Turn.unit 0 = 0 := hinj (by
    rw [he,he]
    unfold k
    rw [cancel_exchange hB 1 _ hv hw,
      cancel_exchange (ρ:=ρ) hB 1 0 (by simp) (by simp)])
  exact one_ne_zero ((unit_length 0).symm.trans (by rw [hz,norm_zero]))

assert_kernel_only quarter_schedule
assert_kernel_only exchange
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
