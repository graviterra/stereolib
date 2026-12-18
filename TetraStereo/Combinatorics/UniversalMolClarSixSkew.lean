import TetraStereo.Combinatorics.UniversalMolClarSixRectangle
import TetraStereo.Combinatorics.UniversalMolClarLoopStarTransition

/-! # A three-site witness for any two distinct matchings

At one differing right site use Y there, X on the partner in
the ket, and Z on the partner in the bra. The transition is
minus i times the positive ordinary overlap.
-/
namespace TetraStereo.Clar.Six
open Finset Equiv Inertia Letter Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {p q : Perm I} {i : I}

def chirality (p q : Perm I) (i : I) := Star.test p q p i false

variable [Fintype I]

theorem chirality_weight (ne : p i ≠ q i) : weight (chirality p q i) = 3 := by
  change (support _).card = _
  rw [chirality,Star.supported]
  simp [Star.triple,ne.symm]

theorem chirality_value (ne : p i ≠ q i) {x : Bits I} (h : Star.accepts p x) :
    coeff (chirality p q i) x = Complex.I := by
  unfold chirality coeff
  rw [←prod_subset (subset_univ (support (Star.test p q p i false))),Star.supported]
  · simp [Star.triple,Star.test,Quantum.phase,Inertia.entry,Quantum.action,ne,ne.symm,h.at_site]
    cases x (.inr i) <;> simp [sign]
  intro j _ out
  have e : Star.test p q p i false j = one := by_contra (fun n => out (mem_filter.mpr ⟨mem_univ j,n⟩))
  simp [e,Quantum.phase,Inertia.entry,Quantum.action]

theorem imaginary (ne : p i ≠ q i) :
    transition p q (chirality p q i) = -(Complex.I * (Star.overlap p q : ℂ)) := by
  rw [transition,chirality,Star.transition p q p q i false Complex.I,Star.xx_transition,mul_neg]
  exact fun h _ => chirality_value ne h

theorem skew (ne : p i ≠ q i) :
    transition p q (chirality p q i) - transition q p (chirality p q i) ≠ 0 := by
  have h : transition q p (chirality p q i) = conj (transition p q (chirality p q i)) :=
    Circle.form_reverse _ _ _
  have a : (Star.overlap p q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Star.overlap_pos p q).ne'
  rw [h,imaginary ne,map_neg,map_mul,Complex.conj_I,Complex.conj_ofReal]
  have e : -(Complex.I * (Star.overlap p q : ℂ)) - -(-Complex.I * (Star.overlap p q : ℂ)) =
      -2 * Complex.I * (Star.overlap p q : ℂ) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) a

assert_kernel_only chirality_weight
assert_kernel_only imaginary
assert_kernel_only skew
end
end TetraStereo.Clar.Six
