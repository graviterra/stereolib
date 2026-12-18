import TetraStereo.Combinatorics.UniversalMolClarSixDoubleHigh

/-! # Folding with either, both or neither of the endpoint tangents
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {n m : ℕ} {l h a : Bool} {D T : Finset ℂ} {P Q : ℂ[X]}

theorem reflection (u : Line D) (v : n ≤ D.card+l.toNat+h.toNat)
    (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) (e : 0 < n)
    (c : l = true → minor P Q 0 1 = 0) (d : h = true → minor P Q n (n-1) = 0)
    (s : Silent P Q D) : Master.skew P Q = 0 := by
  have t : (Master.skew P Q).natDegree ≤ 2*n-2*h.toNat := by
    cases h
    · exact skew_degree p q
    exact high e p q (d rfl)
  have z : X^(1+2*l.toNat) ∣ Master.skew P Q := by
    cases l
    · exact simple_zero _ _
    exact triple_zero (c rfl)
  exact Master.kill u.above t z (by
    cases l <;> cases h <;> simp only [Bool.toNat_false,Bool.toNat_true] at v ⊢ <;> omega)
    (u.negative s)

def degreeAt (n : ℕ) (a l h : Bool) := if a then n else n-l.toNat-h.toNat

theorem fold (u : Line D) (v : n ≤ D.card+l.toNat+h.toNat)
    (w : Above T) (f : Flexible m T) (b : degreeAt n a l h ≤ 2*m+1) :
    Check n a l h (D ∪ T.image root) := by
  cases a
  · exact u.section (by omega) w f b
  intro P Q p q r t g c d s
  exact folded_out w f b p q r t g s (reflection u v p q (g.positive p q) c d
    fun _ i => s _ (mem_union_left _ i))

assert_kernel_only reflection
assert_kernel_only fold
end
end TetraStereo.Clar.Six.Double
