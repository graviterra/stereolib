import TetraStereo.Combinatorics.UniversalHingeFiveBalance
import TetraStereo.Combinatorics.HexagonStrip

/-!
# Diameter versus separation in a dimension-deficient junction

Every balanced signed energy sums to twice a squared norm with opposite
sign. The diagonal term in an interval bound recovers the squared weight
sum. The balance penalty then forces a diameter bound for every affinely
dependent finite family, with a stronger bound when its size is odd.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open Finset HexagonStrip
open scoped InnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem signed_bound {s l u : ℝ} (t : ℝ) (lo : l ≤ s) (hi : s ≤ u) :
    2 * (t * s) ≤ (u+l)*t + (u-l)*|t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_left hi h]
  rw [abs_of_nonpos h]
  linarith [mul_le_mul_of_nonpos_left lo h]

omit [InnerProductSpace ℝ E] in
theorem energy_bound {l u : ℝ} (x : I → E)
    (bounds : ∀ i j, i ≠ j → l ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ u)
    (w : I → ℝ) (hz : ∑ i, w i = 0) :
    2*u*(∑ i, w i ^ 2) - (u-l)*(∑ i, |w i|)^2 ≤
      2 * Flip.form (fun i j => ‖x i-x j‖^2) w := by
  classical
  have pair (i j : I) :
      2 * (w i * w j * ‖x i-x j‖^2) ≤
        (u+l)*(w i*w j) + (u-l)*(|w i| * |w j|) - if i = j then 2*u*w i^2 else 0 := by
    by_cases e : i = j
    · rw [e,if_pos rfl,sub_self,norm_zero,← sq,← sq,sq_abs]
      exact le_of_eq (by ring)
    rw [if_neg e,sub_zero,← abs_mul]
    exact signed_bound _ (bounds i j e).1 (bounds i j e).2
  have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => pair i j))
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,
    ← sum_mul,hz] at h
  unfold Flip.form
  linarith only [h]

/-- Exact balance correction for any finite family admitting an affine dependence. -/
theorem dependent_bound {l u : ℝ} (x : I → E) (dep : ¬ AffineIndependent ℝ x)
    (ord : l ≤ u) (bounds : ∀ i j, i ≠ j → l ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ u) :
    2 * (Fintype.card I : ℝ) * u ≤
      ((Fintype.card I : ℝ)^2 - ((Fintype.card I % 2 : ℕ) : ℝ)) * (u-l) := by
  rw [← Flip.pd_sq_dist_iff,Flip.PD] at dep
  push Not at dep
  obtain ⟨w,hz,ne,h⟩ := dep
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have pos : 0 < ∑ i, w i ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have e : 2*u*(∑ i, w i ^ 2) ≤ (u-l)*(∑ i, |w i|)^2 := by
    linarith only [energy_bound x bounds w hz,h]
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (Fintype.card I)),
    mul_le_mul_of_nonneg_left (balance w hz) (sub_nonneg.mpr ord)]

theorem diameter {l u : ℝ} (x : Fin 5 → V)
    (bounds : ∀ i j, i ≠ j → l ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ u) :
    12*l ≤ 7*u := by
  have dep : ¬ AffineIndependent ℝ x := by
    intro h
    have g := h.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range x))) 1)
    norm_num [V,finrank_euclideanSpace] at g
  have t := bounds 0 1 (by decide)
  have h := dependent_bound x dep (t.1.trans t.2) bounds
  norm_num at h
  linarith

/-- The inner product is the bridge cosine because both bonds have unit length. -/
def Bridge (a b m : V) (δ : ℝ) :=
  ‖a-m‖ = 1 ∧ ‖b-m‖ = 1 ∧ |⟪a-m,b-m⟫_ℝ + 1/3| ≤ δ

theorem bridge_range {a b m : V} {δ : ℝ} (ha : ‖a-m‖ = 1) (hb : ‖b-m‖ = 1) :
    Bridge a b m δ ↔ 8/3 - 2*δ ≤ ‖a-b‖^2 ∧ ‖a-b‖^2 ≤ 8/3 + 2*δ := by
  rw [Bridge,← sub_sub_sub_cancel_right a b m,norm_sub_sq_real,ha,hb,abs_le]
  constructor
  · rintro ⟨_,_,h,k⟩
    constructor <;> linarith
  rintro ⟨h,k⟩
  exact ⟨rfl,rfl,by linarith,by linarith⟩

theorem bridge_lower {δ : ℝ} (x : Fin 5 → V)
    (links : ∀ i j, i ≠ j → ∃ m, Bridge (x i) (x j) m δ) : 20/57 ≤ δ := by
  have g : 12*(8/3 - 2*δ) ≤ 7*(8/3 + 2*δ) := by
    apply diameter x
    intro i j h
    obtain ⟨m,fit⟩ := links i j h
    exact (bridge_range fit.1 fit.2.1).mp fit
  linarith

assert_kernel_only energy_bound
assert_kernel_only dependent_bound
assert_kernel_only diameter
assert_kernel_only bridge_range
assert_kernel_only bridge_lower
end TetraStereo.Combinatorics.Universal.Hinge.Five
