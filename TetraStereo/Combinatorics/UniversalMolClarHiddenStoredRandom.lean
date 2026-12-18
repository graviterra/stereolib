import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredScale

/-! # Arbitrary finite classical choices do not cost a fresh copy -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R : K → ℝ} {A B : K → Result}
  {x y : Result}

theorem random [Fintype K] (f : Distribution P) (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (le : r ≤ geom p q)
    (h : ∀ z, Ledger δ n p q r (A z) (B z)) :
    Ledger δ n p q r (mix P A 0) (mix P B 0) := by
  have t (a : ℝ) : (∑ z, P z * a) = a := by rw [←sum_mul,f.2,one_mul]
  have u : (1-δ)^0 * r ≤ ∑ z, P z*r := by rw [t,pow_zero,one_mul]
  have eq (a : ℝ) (X : K → Result) :
      bill univ 0 a (fun z => scale (P z) (X z)) = mix P X 0 := by
    simp [bill,mix,average,scale]
  have e := combine univ lo hi hp hq hr le (t p) (t q) u
    (A := fun z => scale (P z) (A z)) (B := fun z => scale (P z) (B z))
    (fun z _ => (h z).scale_event (f.1 z))
  rw [zero_add,eq,eq] at e
  exact e

assert_kernel_only random

end Stored

end
end TetraStereo.Clar.Hidden
