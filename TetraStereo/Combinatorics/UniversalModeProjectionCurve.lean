import TetraStereo.Combinatorics.UniversalModeProjectionBase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-! # A finite supply of rational unit vectors for simultaneous avoidance

A plane intersects this parametrized spherical curve at at most four
parameters unless its affine equation vanishes identically. This supplies
a finite choice set even when the coefficients to avoid are arbitrary reals.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

open Polynomial
open scoped InnerProductSpace

def curve (t : ℝ) : V :=
  let d := 1+t^2+t^4
  !₂[2*t/d,2*t^2/d,(1-t^2-t^4)/d]

theorem norm_curve (t : ℝ) : ‖curve t‖ = 1 := by
  have den : 0 < 1+t^2+t^4 := by positivity
  have hh : ‖curve t‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [curve,Fin.sum_univ_succ]
    field_simp
    ring
  nlinarith only [hh,norm_nonneg (curve t)]

def affine (a b c d : ℝ) (v : V) := a + b*v 0 + c*v 1 + d*v 2

def quartic (a b c d : ℝ) : ℝ[X] :=
  C (a+d) + C (2*b)*X^1 + C (a+2*c-d)*X^2 + C (a-d)*X^4

theorem quartic_eval (a b c d t : ℝ) :
    (quartic a b c d).eval t = affine a b c d (curve t) * (1+t^2+t^4) := by
  have den : 0 < 1+t^2+t^4 := by positivity
  simp [quartic,affine,curve]
  field_simp
  ring

theorem quartic_degree (a b c d : ℝ) : (quartic a b c d).natDegree ≤ 4 := by
  unfold quartic
  repeat' apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
  exact natDegree_C_mul_X_pow_le _ _

theorem quartic_ne {a b c d : ℝ} {v : V} (h : affine a b c d v ≠ 0) :
    quartic a b c d ≠ 0 := by
  intro e
  have eq (t : ℝ) : a+d+2*b*t+(a+2*c-d)*t^2+(a-d)*t^4 = 0 := by
    simpa [quartic] using congrArg (Polynomial.eval t) e
  have eqs := And.intro (eq 0) (And.intro (eq 1) (And.intro (eq (-1)) (eq 2)))
  have ha : a = 0 := by linarith only [eqs]
  have hb : b = 0 := by linarith only [eqs]
  have hc : c = 0 := by linarith only [eqs]
  have hd : d = 0 := by linarith only [eqs]
  exact h (by simp [affine,ha,hb,hc,hd])

theorem avoid {J : Type} [Fintype J] (a b c d : J → ℝ) (v : J → V)
    (ok : ∀ j, affine (a j) (b j) (c j) (d j) (v j) ≠ 0) :
    ∃ n : ℕ, n ≤ 4*Fintype.card J ∧
      ∀ j, affine (a j) (b j) (c j) (d j) (curve n) ≠ 0 := by
  classical
  let B (j : J) := (quartic (a j) (b j) (c j) (d j)).roots.toFinset
  let S := Finset.univ.biUnion B
  let T := (Finset.range (4*Fintype.card J+1)).image (Nat.cast : ℕ → ℝ)
  have cnt : S.card ≤ 4*Fintype.card J := by
    refine Finset.card_biUnion_le.trans (le_trans (b:=∑ _ : J, 4) ?_ ?_)
    · refine Finset.sum_le_sum fun j _ => ?_
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (quartic_degree _ _ _ _))
    simp [mul_comm]
  have large : T.card = 4*Fintype.card J+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have bad : ¬ T ⊆ S := fun e => by have := Finset.card_le_card e; omega
  obtain ⟨r,hr,miss⟩ := Finset.not_subset.mp bad
  obtain ⟨n,nn,rfl⟩ := Finset.mem_image.mp hr
  refine ⟨n,Nat.le_of_lt_succ (Finset.mem_range.mp nn),fun j eq => miss ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ?_⟩
  apply (mem_roots (quartic_ne (ok j))).mpr
  rw [IsRoot,quartic_eval,eq,zero_mul]

assert_kernel_only norm_curve
assert_kernel_only quartic_eval
assert_kernel_only quartic_degree
assert_kernel_only quartic_ne
assert_kernel_only avoid
end
end TetraStereo.Combinatorics.Universal.Mode
