import TetraStereo.Engine.RingRotorSplitMatrixRotPositive

/-! # Surjective perturbations of finite-dimensional coercive frames -/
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


lemma perturb_onto {A k : ℝ} (G : Plane →L[ℝ] Plane) (f : Plane → Plane)
    (hg : ∀ v, A*‖v‖ ≤ ‖G v‖) (hf : ∀ x y, ‖f x - f y‖ ≤ k * ‖x-y‖)
    (hk : 0 ≤ k) (hs : k < A) : Function.Surjective (fun x => G x + f x) := by
  have hA := hk.trans_lt hs
  have hi : Function.Injective G.toLinearMap := by
    intro x y h
    change G x = G y at h
    have hr := hg (x-y)
    rw [map_sub,h,sub_self,norm_zero] at hr
    by_contra hne
    exact (mul_pos hA (norm_sub_pos_iff.mpr hne)).not_ge hr
  let e := LinearEquiv.ofBijective G.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have hr (x) : G (e.symm x) = x := e.apply_symm_apply x
  intro y
  let g := fun x => e.symm (y-f x)
  have he (x) : G (g x) = y-f x := hr _
  have hcon : ContractingWith ⟨k/A,div_nonneg hk hA.le⟩ g := by
    refine ⟨show k/A < 1 from (div_lt_one hA).mpr hs,LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    rw [dist_eq_norm,dist_eq_norm]
    have ht := hg (g x - g z)
    rw [map_sub,he,he,sub_sub_sub_cancel_left,norm_sub_rev (f z) (f x)] at ht
    change ‖g x - g z‖ ≤ k/A*‖x-z‖
    rw [div_mul_eq_mul_div,le_div_iff₀' hA]
    exact ht.trans (hf x z)
  let x := hcon.fixedPoint
  have hx : g x = x := hcon.fixedPoint_isFixedPt
  refine ⟨x,?_⟩
  exact eq_sub_iff_add_eq.mp ((congrArg G hx.symm).trans (he x))

def force (S : Model (Fin 2)) (n : ℕ) (x : Plane) := S.after n x + S.before (n+1) x

include H hB in
theorem decompose (n : ℕ) (x : Plane) :
    S.cell n x = S.R (n+1) (h⁻¹ • stiff H n x + force S n x) := by
  simp only [cell,current,hB,force,stiff,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    map_add,map_smul,back_cancel,smul_add]
  abel

assert_kernel_only perturb_onto
assert_kernel_only decompose
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
