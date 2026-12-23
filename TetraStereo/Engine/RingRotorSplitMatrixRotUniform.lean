import TetraStereo.Engine.RingRotorSplitMatrixRotSample

/-! # Uniform corrected tails bounded by the actual projected oscillations -/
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


lemma box_self {r x : Plane} {n : ℕ} (h : x ∈ D.box n r) : r ∈ D.box n r := by
  rcases (D.nonneg n).eq_or_lt with hz|hz
  · rw [D.zero_box n r hz.symm]; exact Set.mem_singleton _
  rw [D.box_iff hz,sub_self,norm_zero]
  exact ⟨((D.box_iff hz).mp h).1,hz⟩

variable {C : ℝ} (F : Regular S C)
include F

lemma residual_bound {q r : Record (Fin 2)} (h : D.Inside q r) (j : ℕ) :
    ‖residual H L q r j‖ ≤ D.osc H L j := by
  rw [Real.norm_eq_abs]
  exact D.osc_max F ⟨_,_,_,h j,D.box_self (h j),rfl⟩

lemma sample_bound (x : Phase (Fin 2)) (m : ℕ) (hx : D.Interior S μ x) :
    ∀ᵐ w ∂bath μ, |D.sample H L x m w| ≤ ∑ j ∈ range m, D.osc H L j := by
  filter_upwards [hx] with w hw
  rw [← Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => D.residual_bound F hw j)

lemma uniform_tail (hs : Summable (D.osc H L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ q r, D.Inside q r →
      |(∑' j, residual H L q r j) - ∑ j ∈ range n, residual H L q r j| ≤ ε := by
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hs.hasSum.tendsto_sum_nat ε hε).exists
  refine ⟨n,fun q r h => ?_⟩
  rw [dist_comm,Real.dist_eq,← hs.sum_add_tsum_nat_add n,add_sub_cancel_left] at hn
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (D.residual_bound F h) hs
  rw [← ht.of_norm.sum_add_tsum_nat_add n,add_sub_cancel_left,← Real.norm_eq_abs]
  have hg := (summable_nat_add_iff n).mpr hs
  have hv := (summable_nat_add_iff n).mpr ht
  exact (norm_tsum_le_tsum_norm hv).trans ((hv.tsum_le_tsum
    (fun j => D.residual_bound F h (j+n)) hg).trans ((le_abs_self _).trans hn.le))

assert_kernel_only residual_bound
assert_kernel_only sample_bound
assert_kernel_only uniform_tail
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
