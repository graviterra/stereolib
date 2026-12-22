import TetraStereo.Engine.RingRotorSplitStoragePolynomial

/-! # Inner and outer radii for the nonlinear finite difference union -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S)

lemma center (n : ℕ) : D.origin n ∈ D.cell n (D.origin n) := by
  have hv : D.valid n (D.origin n) := fun _ _ => ⟨0,by simp [lattice]⟩
  rcases (D.nonneg n).eq_or_lt with h|h
  · simp [cell,h.symm]
  · simp [cell,h.ne',hv,h]

lemma row_zero (n : ℕ) : 0 ∈ (D.cells H.opened).row n :=
  ⟨D.origin n,D.origin n,D.origin n,D.center n,D.center n,(sub_self _).symm⟩

theorem inner {n : ℕ} (hn : 0 < D.radius n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ι → ℝ, ‖x‖ < r → x ∈ (D.cells H.opened).differences := by
  let U := D.cell n (D.origin n)
  have hm : D.origin n ∈ U := D.center _
  have ho : IsOpen U := by
    have hv : D.valid n (D.origin n) := fun _ _ => ⟨0,by simp [lattice]⟩
    simp [U,cell,hn.ne',hv]
  let f := fun x : ι → ℝ => scale S (n+1) • x + frame S n (D.origin n)
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 ∈ frame S n '' U := by simpa [f] using mem_image_of_mem (frame S n) hm
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ((H.opened n _ ho).preimage hf) 0 he
  refine ⟨r,hr,?_⟩
  intro x hx
  have hx' : f x ∈ frame S n '' U := hb (by simpa [Metric.mem_ball] using hx)
  obtain ⟨a,ha,he'⟩ := hx'
  have hrow : x ∈ (D.cells H.opened).row n := by
    refine ⟨D.origin n,a,D.origin n,ha,hm,?_⟩
    funext i
    simp only [Pi.sub_apply,term,← sub_div,he',f,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_sub_cancel_right,mul_div_cancel_left₀ _ (scale_ne S (fun j => (H.step j).ne') _)]
  refine ⟨n+1,fun j => if j = n then x else 0,?_,by simp⟩
  intro j _
  by_cases hj : j = n
  · subst j
    simpa using hrow
  · simpa [hj] using D.row_zero H j

theorem row_bound {n : ℕ} {x : ι → ℝ} (h : x ∈ (D.cells H.opened).row n) :
    ‖x‖ ≤ H.hi * D.weight S n := by
  obtain ⟨r,a,b,ha,hb,rfl⟩ := h
  have hw := D.nonneg n
  have hh := H.hhi
  have ht : ‖a-b‖ ≤ D.mesh n :=
    (norm_sub_le_norm_sub_add_norm_sub a r b).trans (by
      rw [norm_sub_rev r b,mesh,two_mul]
      exact add_le_add (D.within ha) (D.within hb))
  unfold weight
  refine (pi_norm_le_iff_of_nonneg (by unfold mesh; positivity)).mpr fun i => ?_
  simp only [Real.norm_eq_abs,Pi.sub_apply,term,← sub_div,abs_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have he := norm_le_pi_norm (frame S n a - frame S n b) i
  rw [Real.norm_eq_abs] at he
  exact he.trans ((H.lip n _ _).trans (mul_le_mul_of_nonneg_left ht hh.le))

theorem outer (hs : Summable (D.weight S)) {x : ι → ℝ}
    (h : x ∈ (D.cells H.opened).differences) :
    ‖x‖ ≤ H.hi * ∑' j, D.weight S j := by
  obtain ⟨m,d,hm,rfl⟩ := h
  refine (norm_sum_le _ _).trans (le_trans
    (Finset.sum_le_sum (fun j hj => D.row_bound H (hm j (Finset.mem_range.mp hj)))) ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ H.hhi.le
  exact hs.sum_le_tsum _ (fun j _ => by
    have h := D.nonneg j
    unfold weight mesh
    positivity)

assert_kernel_only inner
assert_kernel_only outer

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
