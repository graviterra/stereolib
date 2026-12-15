import TetraStereo.Combinatorics.UniversalBinaryStability

/-!
# Translation cost of a prescribed relation among incident rays

The center absorbs the imbalance of the coefficients. All sites with
nonzero affine weight have forced displacement at the minimum radius.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip
open Packing
open scoped InnerProductSpace
namespace Radius
noncomputable section
variable {I : Type} [Fintype I] {G : Net I} {p q : I → V} {i : I} {w : I → ℝ} {r : ℝ}

def Sparse (G : Net I) (i : I) (w : I → ℝ) : Prop :=
  (∃ s : Finset I, s.card ≤ 4 ∧ ∀ j, w j ≠ 0 → j ∈ s) ∧
  (∀ j, w j ≠ 0 → G.edge i j) ∧ (∃ j, 0 < w j) ∧ (∃ j, w j < 0)

def scale (w : I → ℝ) := (∑ j, |w j|) + |∑ j, w j|

def offset (p : I → V) (i : I) (w : I → ℝ) : V :=
  (scale w)⁻¹ • ∑ j, w j • (p j-p i)

def aim (c : ℝ) (t : V) : V := if 0 ≤ c then t else -t

theorem aim_norm (c : ℝ) (t : V) : ‖aim c t‖ = ‖t‖ := by unfold aim; split <;> simp

theorem aim_smul (c : ℝ) (t : V) : c • aim c t = |c| • t := by
  unfold aim
  split
  · rw [abs_of_nonneg (by assumption)]
  · rw [abs_of_neg (lt_of_not_ge (by assumption)),neg_smul,smul_neg]

theorem Sparse.pos (h : Sparse G i w) : 0 < scale w := by
  obtain ⟨j,hj⟩ := h.2.2.1
  exact add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun k _ => abs_nonneg (w k))
      ⟨j,Finset.mem_univ j,abs_pos.mpr hj.ne'⟩) (abs_nonneg _)

omit [Fintype I] in
theorem Sparse.center (h : Sparse G i w) : w i = 0 :=
  by_contra fun n => G.loopless i (h.2.1 i n)

theorem Sparse.balance (h : Sparse G i w) (p : I → V) :
    ∑ j, w j • (p j-p i) = scale w • offset p i w :=
  (smul_inv_smul₀ h.pos.ne' _).symm

theorem Sparse.translate (h : Sparse G i w) (p : I → V) {c : V}
    (hc : (∑ j, w j) • c = |∑ j, w j| • offset p i w) :
    (∑ j, w j • ((p j - aim (w j) (offset p i w)) - (p i+c))) = 0 := by
  have ident (j : I) : (p j - aim (w j) (offset p i w)) - (p i+c) =
      (p j-p i)-aim (w j) (offset p i w)-c := by abel
  simp only [ident,smul_sub,aim_smul,Finset.sum_sub_distrib,← Finset.sum_smul]
  have eq := h.balance p
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,scale,add_smul] at eq
  rw [hc,eq]
  abel

omit [Fintype I] in
private theorem face {x t : V} (hx : ‖x‖ ≤ ‖t‖) : ⟪t,x⟫_ℝ ≤ ‖t‖^2 :=
  (real_inner_le_norm t x).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))

omit [Fintype I] in
private theorem touch {x t : V} (hx : ‖x‖ ≤ ‖t‖) (e : ⟪t,x⟫_ℝ = ‖t‖^2) : x = t := by
  have g := norm_sub_sq_real t x
  have a := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [e] at g
  have z : ‖t-x‖ = 0 := by nlinarith only [g,a]
  exact (sub_eq_zero.mp (norm_eq_zero.mp z)).symm

def loss (c : ℝ) (x t : V) := |c| * ‖t‖^2 - ⟪t,c • x⟫_ℝ

theorem loss_nonneg {x t : V} (c : ℝ) (hx : ‖x‖ ≤ ‖t‖) : 0 ≤ loss c x t := by
  rw [loss,sub_nonneg,real_inner_smul_right]
  rcases le_or_gt 0 c with a|a
  · rw [abs_of_nonneg a]; exact mul_le_mul_of_nonneg_left (face hx) a
  have e := mul_le_mul_of_nonneg_left (face ((norm_neg x).le.trans hx)) (neg_nonneg.mpr a.le)
  rwa [inner_neg_right,neg_mul_neg,← abs_of_neg a] at e

theorem loss_zero {x t : V} {c : ℝ} (hx : ‖x‖ ≤ ‖t‖)
    (eq : loss c x t = 0) (nz : c ≠ 0) : x = aim c t := by
  rw [loss,sub_eq_zero,real_inner_smul_right] at eq
  unfold aim
  split
  · rename_i h
    rw [abs_of_nonneg h] at eq
    exact touch hx (mul_left_cancel₀ nz eq.symm)
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),neg_mul] at eq
  have z : -x = t := by
    apply touch ((norm_neg x).le.trans hx)
    rw [inner_neg_right,neg_eq_iff_eq_neg]
    apply mul_left_cancel₀ nz
    rwa [mul_neg,eq_comm]
  exact neg_eq_iff_eq_neg.mp z

assert_kernel_only Sparse.translate
assert_kernel_only loss_zero
end
end Radius
end TetraStereo.Combinatorics.Universal.Binary
