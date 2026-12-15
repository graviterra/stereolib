import TetraStereo.Combinatorics.HexagonStrip

/-!
# One shared center displacement in a pair of bond vectors

A common center error cancels in the difference of two incident vectors.
The two endpoint errors contribute against the difference and sum of
two dual vectors. Keeping these terms coupled gives an upper bound on
the change of angle which applies even at a vanishing perturbed sum.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A norming functional in the closed unit ball also covers the zero vector. -/
theorem norming (x : E) : ∃ q : E, ‖q‖ ≤ 1 ∧ ⟪q,x⟫_ℝ = ‖x‖ := by
  by_cases z : x = 0
  · exact ⟨0,by simp,by simp [z]⟩
  have p : 0 < ‖x‖ := norm_pos_iff.mpr z
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ p.ne',
      one_mul]

private theorem support {q : E} (hq : ‖q‖ ≤ 1) (x : E) : ⟪q,x⟫_ℝ ≤ ‖x‖ :=
  (real_inner_le_norm q x).trans ((mul_le_mul_of_nonneg_right hq (norm_nonneg x)).trans_eq
    (one_mul _))

private theorem perturb {x : E} {r : ℝ} (h : ‖x‖ ≤ r) (q : E) :
    ⟪q,x⟫_ℝ ≤ ‖q‖ * r :=
  (real_inner_le_norm q x).trans (mul_le_mul_of_nonneg_left h (norm_nonneg q))

theorem shared_center {u v i j k t q : E} {r : ℝ}
    (hi : ‖i‖ ≤ r) (hj : ‖j‖ ≤ r) (hk : ‖k‖ ≤ r)
    (hq : ‖q‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (eq : ⟪q,(u+j-i)+(v+k-i)⟫_ℝ = ‖(u+j-i)+(v+k-i)‖) :
    ‖(u+j-i)+(v+k-i)‖ - ‖(u+j-i)-(v+k-i)‖ ≤
      ⟪q,u+v⟫_ℝ - ⟪t,u-v⟫_ℝ + r*(2 + ‖q-t‖ + ‖q+t‖) := by
  have ci := (support hq (-i)).trans ((norm_neg i).le.trans hi)
  have cj := perturb hj (q-t)
  have ck := perturb hk (q+t)
  have d := support ht ((u+j-i)-(v+k-i))
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,inner_neg_right]
    at ci cj ck d eq ⊢
  linarith only [ci,cj,ck,d,eq]

/-- The tangent upper bound on a square root, expanded at the positive length a. -/
def tangent (t : E) (a : ℝ) := (1 + ‖t‖^2 + a^2)/(2*a)

private theorem minus_tangent {q : E} {a : ℝ} (t : E) (hq : ‖q‖ ≤ 1) (ha : 0 < a) :
    ‖q-t‖ ≤ tangent t a - (1/a)*⟪q,t⟫_ℝ := by
  have h := pow_le_pow_left₀ (norm_nonneg q) hq 2
  have z := sq_nonneg (‖q-t‖ - a)
  have e := norm_sub_sq_real q t
  unfold tangent
  field_simp
  linarith only [h,z,e]

private theorem plus_tangent {q : E} {b : ℝ} (t : E) (hq : ‖q‖ ≤ 1) (hb : 0 < b) :
    ‖q+t‖ ≤ tangent t b + (1/b)*⟪q,t⟫_ℝ := by
  simpa only [sub_neg_eq_add,norm_neg,tangent,inner_neg_right,mul_neg] using
    minus_tangent (-t) hq hb

def dual (u v t : E) (r a b : ℝ) : ℝ :=
  ‖u+v + (r*(1/b-1/a)) • t‖ - ⟪t,u-v⟫_ℝ + r*(2 + tangent t a + tangent t b)

theorem dual_bound {u v i j k t : E} {r a b : ℝ}
    (hi : ‖i‖ ≤ r) (hj : ‖j‖ ≤ r) (hk : ‖k‖ ≤ r)
    (ht : ‖t‖ ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    ‖(u+j-i)+(v+k-i)‖ - ‖(u+j-i)-(v+k-i)‖ ≤ dual u v t r a b := by
  obtain ⟨q,hq,eq⟩ := norming ((u+j-i)+(v+k-i))
  apply (shared_center hi hj hk hq ht eq).trans
  have hr := (norm_nonneg _).trans hi
  have g := support hq (u+v + (r*(1/b-1/a)) • t)
  rw [inner_add_right,real_inner_smul_right] at g
  have m := mul_le_mul_of_nonneg_left (minus_tangent t hq ha) hr
  have p := mul_le_mul_of_nonneg_left (plus_tangent t hq hb) hr
  unfold dual
  linarith only [m,p,g]

theorem negative_iff (u v : E) :
    ‖u+v‖ - ‖u-v‖ < 0 ↔ ⟪u,v⟫_ℝ < 0 := by
  have h : ‖u+v‖ < ‖u-v‖ ↔ ‖u+v‖^2 < ‖u-v‖^2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [sub_neg,h,norm_add_sq_real,norm_sub_sq_real]
  constructor <;> intro e <;> linarith only [e]

theorem dual_obtuse {u v i j k t : E} {r a b : ℝ}
    (hi : ‖i‖ ≤ r) (hj : ‖j‖ ≤ r) (hk : ‖k‖ ≤ r)
    (ht : ‖t‖ ≤ 1) (ha : 0 < a) (hb : 0 < b) (d : dual u v t r a b < 0) :
    ⟪u+j-i,v+k-i⟫_ℝ < 0 :=
  (negative_iff _ _).mp (lt_of_le_of_lt (dual_bound hi hj hk ht ha hb) d)

assert_kernel_only norming
assert_kernel_only shared_center
assert_kernel_only dual_bound
assert_kernel_only negative_iff
assert_kernel_only dual_obtuse

end
end TetraStereo.Combinatorics.Universal.Binary
