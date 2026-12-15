import TetraStereo.Combinatorics.UniversalModeTransfer
import TetraStereo.Combinatorics.UniversalModeSpectrumShell

/-! # A canonical high-dimensional model carrying every shift at once

Only squared distances are averaged. The individual lengths, angles
and signs may differ at every site. The mean has an exact realization
in a product space. Projection onto the zero shift recovers the original
placement, so a forbidden affine equality cannot appear in this lift.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [AddCommGroup I]

def profile (p : I → E) (j : I) := (∑ i, ‖p i - p (i+j)‖^2)/(Fintype.card I : ℝ)
def Table (d : I → ℝ) (p : I → E) := ∀ i k, ‖p i-p k‖^2 = d (k-i)

theorem shell_total [DecidableEq I] (p : I → E) (j : I) :
    energy (shell j) p = ∑ i, ‖p i-p (i+j)‖^2 := by
  have row (i : I) : ∑ k, shell j i k * ⟪p i,p k⟫_ℝ =
      2*‖p i‖^2 - ⟪p i,p (i+j)⟫_ℝ - ⟪p i,p (i-j)⟫_ℝ := by
    simp [shell,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have shift (f : I → ℝ) : ∑ i, f (i+j) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight j) f
  have mixed : (∑ i, ⟪p i,p (i+j)⟫_ℝ) = ∑ i, ⟪p i,p (i-j)⟫_ℝ := by
    rw [← shift (fun i => ⟪p i,p (i-j)⟫_ℝ)]
    exact Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right,real_inner_comm]
  simp only [energy,row,norm_sub_sq_real,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [shift (fun i => ‖p i‖^2),← mixed]
  ring

omit [InnerProductSpace ℝ E] in
theorem profile_of_table {p : I → E} {d : I → ℝ} (h : Table d p) : profile p = d := by
  funext i
  unfold Table at h
  simp only [profile,h,add_sub_cancel_left,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (show (Fintype.card I : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

abbrev Bundle (I : Type) := PiLp 2 (fun _ : I => V)

def lift (p : I → V) (i : I) : Bundle I := WithLp.toLp 2 (fun r =>
  (Real.sqrt (Fintype.card I : ℝ))⁻¹ • p (i+r))

theorem lift_table (p : I → V) : Table (profile p) (lift p) := by
  have count : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro i k
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  unfold profile
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun a => ‖p a-p (a+(k-i))‖^2),Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : i+r+(k-i) = k+r := by abel
  rw [real_inner_self_eq_norm_sq]
  let a := (Real.sqrt (Fintype.card I : ℝ))⁻¹
  change ‖a • p (i+r) - a • p (k+r)‖^2 = ‖p (i+r)-p (i+r+(k-i))‖^2 / _
  unfold a
  rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt count.le,e,div_eq_mul_inv,mul_comm]

theorem lift_safe (p : I → V) : NoNew p (lift p) := by
  intro j a b c eq
  have h := congrArg (fun x : Bundle I => x 0) eq
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let s := (Real.sqrt (Fintype.card I : ℝ))⁻¹
  have nz : s ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr pos)).ne'
  apply (smul_eq_zero.mp (show s • residual p j a b c = 0 from ?_)).resolve_left nz
  simp only [residual,xdir,ydir,zdir,lift,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
    PiLp.zero_apply,add_zero,← smul_sub] at h
  unfold s residual xdir ydir zdir
  rw [smul_add,smul_add,smul_comm _ a,smul_comm _ b,smul_comm _ c]
  exact h

assert_kernel_only shell_total
assert_kernel_only profile_of_table
assert_kernel_only lift_table
assert_kernel_only lift_safe
end
end TetraStereo.Combinatorics.Universal.Mode
