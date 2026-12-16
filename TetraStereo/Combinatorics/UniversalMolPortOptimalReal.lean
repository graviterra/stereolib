import TetraStereo.Combinatorics.UniversalMolPortOptimal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# The real degree-five extremum on reciprocal integers

The feasibility proof transfers from the rational certificate by exact coercion.
For a competitor with arbitrary real coefficients, continuity gives its bound at
zero and interpolation makes the error at one a sum of six nonnegative errors.
Equality therefore fixes six values and hence the polynomial itself.

The admissible set uses every integer index at least two. The result concerns
this optimization problem and supplies no lower bound on reconstruction arity.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
open Polynomial

/-- The same coefficients as the rational witness in the reconstruction proof. -/
noncomputable def fiveReal : ℝ[X] :=
  C (1/5940) * (C 103374600 * X^5 - C 115314134 * X^4 + C 43793141 * X^3 -
    C 6670864 * X^2 + C 352381 * X)

def AdmissibleFive (P : ℝ[X]) : Prop :=
  P.natDegree ≤ 5 ∧ ∀ d : ℕ, 1 < d → P.eval (d : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1

theorem fiveReal_cast (x : ℚ) : fiveReal.eval (x : ℝ) = (five x : ℝ) := by
  simp only [fiveReal, five, eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X]
  push_cast
  ring

theorem optimal_five_real_sharp :
    AdmissibleFive fiveReal ∧ |fiveReal.eval 1| = 709309/165 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold fiveReal
    compute_degree!
  · intro d hd
    have ev := fiveReal_cast (d : ℚ)⁻¹
    rw [Rat.cast_inv, Rat.cast_natCast] at ev
    rw [ev, Set.mem_Icc]
    exact_mod_cast five_bounds d hd
  · have ev := fiveReal_cast 1
    rw [Rat.cast_one, five_one] at ev
    rw [ev]
    norm_num

open Filter Topology in
private theorem admissible_zero (P : ℝ[X]) (h : AdmissibleFive P) :
    P.eval 0 ∈ Set.Icc (0 : ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto ((P.continuous.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat)
  exact (eventually_gt_atTop (1 : ℕ)).mono h.2

theorem five_real_interpolation (P : ℝ[X]) (h : P.natDegree ≤ 5) :
    P.eval 1 = 13824/115 * P.eval (1/2) - 13122/11 * P.eval (1/3) +
      16384/7 * P.eval (1/4) - 33614/15 * P.eval (1/7) +
      9765625/5313 * P.eval (1/25) - 864 * P.eval 0 := by
  have lt : P.natDegree < 6 := h.trans_lt (by decide)
  simp only [eval_eq_sum_range' lt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private theorem samples (P : ℝ[X]) (h : AdmissibleFive P) :
    P.eval (1/2) ∈ Set.Icc (0 : ℝ) 1 ∧ P.eval (1/3) ∈ Set.Icc (0 : ℝ) 1 ∧
    P.eval (1/4) ∈ Set.Icc (0 : ℝ) 1 ∧ P.eval (1/7) ∈ Set.Icc (0 : ℝ) 1 ∧
    P.eval (1/25) ∈ Set.Icc (0 : ℝ) 1 ∧ P.eval 0 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_,?_,?_,?_,?_,admissible_zero P h⟩
  · simpa [one_div] using h.2 2 (by decide)
  · simpa [one_div] using h.2 3 (by decide)
  · simpa [one_div] using h.2 4 (by decide)
  · simpa [one_div] using h.2 7 (by decide)
  · simpa [one_div] using h.2 25 (by decide)

theorem five_real_interval (P : ℝ[X]) (h : AdmissibleFive P) :
    -(709144/165) ≤ P.eval 1 ∧ P.eval 1 ≤ 709309/165 := by
  obtain ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨e,E⟩,⟨f,F⟩⟩ := samples P h
  constructor
  · linarith only [five_real_interpolation P h.1,a,B,c,D,e,F]
  · linarith only [five_real_interpolation P h.1,A,b,C,d,E,f]

theorem optimal_five_real (P : ℝ[X]) (h : AdmissibleFive P) : |P.eval 1| ≤ 709309/165 := by
  obtain ⟨lo,hi⟩ := five_real_interval P h
  exact abs_le.mpr ⟨by linarith only [lo],hi⟩

private theorem saturated_real (P : ℝ[X]) (h : AdmissibleFive P)
    (he : |P.eval 1| = 709309/165) :
    P.eval (1/2) = 1 ∧ P.eval (1/3) = 0 ∧ P.eval (1/4) = 1 ∧
    P.eval (1/7) = 0 ∧ P.eval (1/25) = 1 ∧ P.eval 0 = 0 := by
  have top : P.eval 1 = 709309/165 := by
    rcases le_total 0 (P.eval 1) with hpos|hneg
    · rwa [abs_of_nonneg hpos] at he
    · rw [abs_of_nonpos hneg] at he
      linarith only [he,(five_real_interval P h).1]
  obtain ⟨⟨_,A⟩,⟨b,_⟩,⟨_,C⟩,⟨d,_⟩,⟨_,E⟩,⟨f,_⟩⟩ := samples P h
  have z := five_real_interpolation P h.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [z,top,A,b,C,d,E,f]

theorem optimal_five_real_unique (P : ℝ[X]) (h : AdmissibleFive P) :
    |P.eval 1| = 709309/165 ↔ P = fiveReal := by
  obtain ⟨ad,sharp⟩ := optimal_five_real_sharp
  constructor
  · intro he
    obtain ⟨a,b,c,d,e,f⟩ := saturated_real P h he
    obtain ⟨A,B,C,D,E,F⟩ := saturated_real fiveReal ad sharp
    apply eq_of_natDegree_lt_card_of_eval_eq' P fiveReal {1/2,1/3,1/4,1/7,1/25,0}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [a,b,c,d,e,f,A,B,C,D,E,F]
    · apply (max_le h.1 ad.1).trans_lt
      norm_num [Finset.card_insert_of_notMem]
  · rintro rfl
    exact sharp

assert_kernel_only fiveReal_cast
assert_kernel_only five_real_interpolation
assert_kernel_only five_real_interval
assert_kernel_only optimal_five_real
assert_kernel_only optimal_five_real_sharp
assert_kernel_only optimal_five_real_unique
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
