import TetraStereo.Combinatorics.UniversalEnergyTameRoots
import TetraStereo.Combinatorics.UniversalDecide
import Mathlib.RingTheory.Algebraic.Defs

/-!
# A rational polynomial containing all boundary values

Multiply the written comparison differences after skipping identically
zero factors. This computes low-degree-first rational coefficients.
The real roots, with multiplicity, are exactly the cuts from the scalar
sign analysis. Some of these cuts need not change the formula's truth.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Energy Polynomial

private def clean (p : UP Unit) : UP Unit :=
  if (UP.zeroTest p).check (fun _ => 0) then [1] else p

private theorem clean_spec (p : UP Unit) :
    UP.spec (fun _ => 0) (clean p) ≠ 0 ∧
    (UP.spec (fun _ => 0) (clean p)).natDegree ≤ (UP.spec (fun _ => 0) p).natDegree ∧
    (UP.spec (fun _ => 0) (clean p)).roots = (UP.spec (fun _ => 0) p).roots := by
  have eq : (UP.zeroTest p).check (fun _ => 0) = true ↔ UP.spec (fun _ => 0) p = 0 := by
    simp [Formula.check_iff]
  unfold clean
  split
  · rename_i h
    simp [eq.mp h]
  rename_i h
  exact ⟨mt eq.mpr h,le_rfl,rfl⟩

def cutProduct : Formula Unit → UP Unit
  | .top | .bot => [1]
  | .lt a b | .le a b | .eq a b => clean (expand () (.sub a b))
  | .and f g | .or f g => UP.times (cutProduct f) (cutProduct g)
  | .not f => cutProduct f

theorem cutProduct_spec (f : Formula Unit) :
    UP.spec (fun _ => 0) (cutProduct f) ≠ 0 ∧
    (UP.spec (fun _ => 0) (cutProduct f)).natDegree ≤ cutBound () f ∧
    (UP.spec (fun _ => 0) (cutProduct f)).roots = cuts () (fun _ => 0) f := by
  induction f with
  | top | bot => simp [cutProduct,cutBound,cuts]
  | lt a b | le a b | eq a b =>
    obtain ⟨hn,hd,hr⟩ := clean_spec (expand () (.sub a b))
    exact ⟨hn,hd.trans (degree_bound () (fun _ => 0) _),hr⟩
  | and f g l r | or f g l r =>
    rw [cutProduct,UP.spec_times,cutBound,cuts]
    have hn := mul_ne_zero l.1 r.1
    exact ⟨hn,natDegree_mul_le_of_le l.2.1 r.2.1,by rw [roots_mul hn,l.2.2,r.2.2]⟩
  | not f ih => exact ih

/-- Rational output coefficients, constant term first. Trailing zeroes
are permitted. This computation needs no real root approximation. -/
def cutCoeffs (f : Formula Unit) : List ℚ :=
  (cutProduct f).map (Expr.evalQ (fun _ => 0))

noncomputable def readCoeffs : List ℚ → ℚ[X]
  | [] => 0
  | a::p => C a + X * readCoeffs p

noncomputable def cutPolynomial (f : Formula Unit) := readCoeffs (cutCoeffs f)

theorem readCoeffs_map (p : UP Unit) :
    (readCoeffs (p.map (Expr.evalQ (fun _ => 0)))).map (algebraMap ℚ ℝ) =
      UP.spec (fun _ => 0) p := by
  induction p with
  | nil => simp [readCoeffs]
  | cons a p ih => simp [readCoeffs,ih]

theorem cutPolynomial_spec (f : Formula Unit) :
    cutPolynomial f ≠ 0 ∧ (cutPolynomial f).natDegree ≤ cutBound () f ∧
    ((cutPolynomial f).map (algebraMap ℚ ℝ)).roots = cuts () (fun _ => 0) f := by
  obtain ⟨hn,hd,hr⟩ := cutProduct_spec f
  rw [← readCoeffs_map] at hn hd hr
  rw [natDegree_map] at hd
  refine ⟨fun h => hn ?_,hd,hr⟩
  change (cutPolynomial f).map _ = _
  rw [h,Polynomial.map_zero]

theorem cutPolynomial_aeval (f : Formula Unit) (a : ℝ) :
    aeval a (cutPolynomial f) = 0 ↔ a ∈ cuts () (fun _ => 0) f := by
  obtain ⟨hn,_,hr⟩ := cutPolynomial_spec f
  rw [← hr,mem_roots (map_ne_zero hn),IsRoot,eval_map_algebraMap]

assert_kernel_only cutProduct_spec
assert_kernel_only cutPolynomial_spec
assert_kernel_only cutPolynomial_aeval

end TetraStereo.Combinatorics.Universal.Cell
