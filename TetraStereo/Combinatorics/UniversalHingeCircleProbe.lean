import TetraStereo.Combinatorics.UniversalHingeCirclePoint
import Mathlib.Algebra.Polynomial.Roots

/-! # Each admissible plane excludes at most two parameters

With the circle parametrized by t, the plane equation has positive
denominator 1+t². Its numerator vanishes identically only when the whole
circle lies in the plane. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Polynomial

variable {a b : V} {r s : ℝ}

def circleProbe (a b : V) (r s : ℝ) (F : CircleFrame (b-a)) (q : V × V) :
    Polynomial ℝ :=
  let k := ⟪q.1,center a b r s-q.2⟫_ℝ
  let u := height a b r s * ⟪q.1,F.u⟫_ℝ
  let v := height a b r s * ⟪q.1,F.v⟫_ℝ
  C (k+u) + C (2*v)*X + C (k-u)*X^2

theorem circleProbe_eval (F : CircleFrame (b-a)) (q : V × V) (t : ℝ) :
    (circleProbe a b r s F q).eval t =
      ⟪q.1,circlePoint a b r s F t-q.2⟫_ℝ * (1+t^2) := by
  have den : 0 < 1+t^2 := by positivity
  rw [circlePoint,add_sub_right_comm,inner_add_right,real_inner_smul_right,
    CircleFrame.turn,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp only [circleProbe,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  field_simp
  ring

theorem circleProbe_degree (F : CircleFrame (b-a)) (q : V × V) :
    (circleProbe a b r s F q).natDegree ≤ 2 := by
  unfold circleProbe
  dsimp only
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; decide
    rw [← pow_one (X : Polynomial ℝ)]
    exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
  exact natDegree_C_mul_X_pow_le _ _

theorem circleProbe_ne (F : CircleFrame (b-a)) (q : V × V)
    (hh : 0 < height a b r s) (ok : admissiblePlane a b r s q) :
    circleProbe a b r s F q ≠ 0 := by
  intro e
  let k := ⟪q.1,center a b r s-q.2⟫_ℝ
  let u := height a b r s * ⟪q.1,F.u⟫_ℝ
  let v := height a b r s * ⟪q.1,F.v⟫_ℝ
  have at_t (t : ℝ) : k+u+2*v*t+(k-u)*t^2 = 0 := by
    simpa [circleProbe,k,u,v] using congrArg (Polynomial.eval t) e
  have eq := And.intro (at_t 0) (And.intro (at_t 1) (at_t (-1)))
  have k0 : k = 0 := by linarith only [eq]
  have u0 : u = 0 := by linarith only [eq]
  have v0 : v = 0 := by linarith only [eq]
  exact (ok.2.resolve_left (not_not.mpr k0)) (F.axial q.1
    ((mul_eq_zero.mp u0).resolve_left hh.ne') ((mul_eq_zero.mp v0).resolve_left hh.ne'))

theorem circle_avoid_bounded (F : CircleFrame (b-a)) (hh : 0 < height a b r s)
    (bad : List (V × V)) (valid : ∀ q ∈ bad, admissiblePlane a b r s q) :
    ∃ n : ℕ, n ≤ 2 * bad.length ∧
      ∀ q ∈ bad, ⟪q.1,circlePoint a b r s F (n+1)-q.2⟫_ℝ ≠ 0 := by
  classical
  let B (q : V × V) := (circleProbe a b r s F q).roots.toFinset
  let S := bad.toFinset.biUnion B
  let T := (Finset.range (2 * bad.length + 1)).image (fun n : ℕ => (n : ℝ)+1)
  have cnt : S.card ≤ 2 * bad.length := by
    refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _ ∈ bad.toFinset, 2) ?_ ?_)
    · refine Finset.sum_le_sum fun q _ => ?_
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (circleProbe_degree _ _))
    rw [Finset.sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)
  have inj : Function.Injective (fun n : ℕ => (n : ℝ)+1) :=
    fun _ _ e => Nat.cast_injective (add_right_cancel e)
  have large : T.card = 2 * bad.length + 1 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  have miss : ¬ T ⊆ S := fun e => by have := Finset.card_le_card e; omega
  obtain ⟨x,hx,no⟩ := Finset.not_subset.mp miss
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨n,Nat.le_of_lt_succ (Finset.mem_range.mp hn),fun q hq eq => no ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨q,List.mem_toFinset.mpr hq,Multiset.mem_toFinset.mpr ?_⟩
  apply (mem_roots (circleProbe_ne F q hh (valid q hq))).mpr
  rw [IsRoot,circleProbe_eval,eq,zero_mul]

assert_kernel_only circleProbe_eval
assert_kernel_only circleProbe_degree
assert_kernel_only circleProbe_ne
assert_kernel_only circle_avoid_bounded
end
end TetraStereo.Combinatorics.Universal.Hinge
