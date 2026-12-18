import TetraStereo.Combinatorics.UniversalMolClarPhysicalVariation

/-! # The positive singlet overlap bounds two distinct experiments

The total variation of any two-X setting is at most the common
overlap. Any X/Z Pauli moment, at any weight, has gap at most
twice this overlap. Both bounds use the same four-drawing pair.
-/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {i j : Sites I}

def reach (P Q : Drawing E) (i j : Sites I) :=
  ∑ x, ‖Bonds.bond P.val x * Bonds.bond Q.val (turn i j x)‖

theorem reach_bound (P Q : Drawing E) (i j : Sites I) :
    reach P Q i j ≤ Star.overlap P.val Q.val := by
  by_cases g : Star.Connected P.val Q.val (xx i j)
  · obtain ⟨a,p,q⟩ := g
    apply le_of_eq
    rw [reach,Star.overlap]
    conv_rhs => rw [←Equiv.sum_comp (Star.shift a)]
    refine sum_congr rfl fun x _ => ?_
    have h := Star.term_norm (w := xx i j) p q x
    rw [Star.bond_real,norm_mul,Star.coeff_norm,mul_one,xx_flip] at h
    exact h
  have h (x : Bits I) : Bonds.bond P.val x * Bonds.bond Q.val (turn i j x) = 0 := by
    by_cases p : Star.accepts P.val x
    · rw [←xx_flip,Star.bond_off (show ¬Star.accepts Q.val (flipWord (xx i j) x)
        from fun q => g ⟨x,p,q⟩),mul_zero]
    rw [Star.bond_off p,zero_mul]
  simp only [reach,h,norm_zero,sum_const_zero]
  exact (Star.overlap_pos ..).le

theorem cross_bound (P Q R S : Drawing E) (i j : Sites I) :
    (∑ x, crossNorm (state P Q R S) (state R S P Q) i j x) ≤
      (reach P Q i j + reach Q P i j) + (reach R S i j + reach S R i j) := by
  simp only [reach,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [crossNorm,coherence_eq]
  exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))

theorem collision.variation_le (f : collision P Q R S) (h : i ≠ j) :
    variation (vector (state P Q R S)) (vector (state R S P Q)) (xmask i j) ≤
      Star.overlap P.val Q.val := by
  rw [variation_eq h (balanced (drawn_state ..)) (balanced (drawn_state ..)) f.same]
  apply div_le_of_le_mul₀ (by norm_num) (Star.overlap_pos _ _).le
  refine (cross_bound ..).trans ?_
  refine (add_le_add (add_le_add (reach_bound ..) (reach_bound ..))
    (add_le_add (reach_bound ..) (reach_bound ..))).trans ?_
  rw [Star.overlap_swap Q.val P.val,Star.overlap_swap S.val R.val,←f.overlap]
  linarith

theorem collision.pauli_le (f : collision P Q R S) {w : Quantum.Word (Sites I)} (p : ∀ k, w k ≠ Y) :
    ‖Physical.contrast (vector (state P Q R S)) (vector (state R S P Q)) (matrix w)‖ ≤
      2 * Star.overlap P.val Q.val := by
  rw [transition _ _ _ _ _ (xz_symmetric p),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Star.bound ..) ((Star.bound ..).trans_eq f.overlap.symm))

assert_kernel_only reach_bound
assert_kernel_only cross_bound
assert_kernel_only collision.variation_le
assert_kernel_only collision.pauli_le
end
end TetraStereo.Clar.Physical
