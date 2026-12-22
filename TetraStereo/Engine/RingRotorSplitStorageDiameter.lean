import TetraStereo.Engine.RingRotorSplitStorageInterval

/-! # Inverse Lipschitz bounds force full scalar reach at infinite width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open Filter
variable {ι : Type*} [Fintype ι] [Unique ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S) {L : NNReal}

theorem osc_lower (n : ℕ) (hl : AntilipschitzWith L (frame S n)) :
    D.weight S n ≤ (L:ℝ) * D.oscillation H n := by
  have hp := abs_pos.mpr (scale_ne S (fun j => (H.step j).ne') (n+1))
  rw [weight,div_le_iff₀ hp,mesh]
  let C := (L:ℝ) * D.oscillation H n * |scale S (n+1)|
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg L.coe_nonneg (D.osc_nn H n)) hp.le
  by_contra! h
  have hu : C < 2 * D.radius n := h
  have hr : 0 < D.radius n := by linarith
  let t := (C + 2 * D.radius n)/4
  have ht : 0 < t := by unfold t; linarith
  have hh : t < D.radius n := by unfold t; linarith
  let r := D.origin n
  let a := r + fun _ => t
  let b := r - fun _ => t
  have hv : D.valid n r := fun _ _ => ⟨0,by simp [lattice,r]⟩
  have ha : a ∈ D.cell n r := by
    rw [cell,if_neg hr.ne',if_pos hv,Metric.mem_ball,dist_eq_norm,single_norm]
    simpa [a,abs_of_pos ht] using hh
  have hb : b ∈ D.cell n r := by
    rw [cell,if_neg hr.ne',if_pos hv,Metric.mem_ball,dist_eq_norm,single_norm]
    simpa [b,abs_of_pos ht] using hh
  let y := term S n a - term S n b
  have hy : ‖y‖ ≤ D.oscillation H n := D.osc_ge H ⟨r,a,b,ha,hb,rfl⟩
  have he : frame S n a - frame S n b = scale S (n+1) • y := by
    funext i
    simp only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,term,← sub_div,
      mul_div_cancel₀ _ (scale_ne S (fun j => (H.step j).ne') _)]
  have h₁ := antilipschitzWith_iff_le_mul_dist.mp hl a b
  have hab : ‖a-b‖ = 2*t := by
    rw [single_norm,Pi.sub_apply]
    simp only [a,b,Pi.add_apply,Pi.sub_apply]
    rw [show r default + t - (r default - t) = 2*t by ring,abs_of_pos (by positivity)]
  rw [dist_eq_norm,dist_eq_norm,hab,he,norm_smul,Real.norm_eq_abs] at h₁
  have h₂ : 2*t ≤ C := h₁.trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hp.le) L.coe_nonneg).trans_eq
      (by unfold C; ring))
  unfold t at h₂
  linarith

theorem scalar_unbounded (hl : ∀ n, AntilipschitzWith L (frame S n))
    (hd : ¬ Summable (D.weight S)) :
    (D.cells H.opened).differences = univ := by
  have ho : ¬ Summable (D.oscillation H) := by
    intro hs
    refine hd (Summable.of_nonneg_of_le (fun j => ?_) (fun j => D.osc_lower H j (hl j))
      (hs.mul_left (L:ℝ)))
    have h := D.nonneg j
    unfold weight mesh
    positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (D.osc_nn H)).mp ho
  exact eq_univ_of_forall fun x =>
    (D.scalar_union H).mpr (.inr (ht.eventually (eventually_gt_atTop ‖x‖)).exists)

assert_kernel_only osc_lower
assert_kernel_only scalar_unbounded

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
