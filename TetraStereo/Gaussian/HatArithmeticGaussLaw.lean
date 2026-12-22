import TetraStereo.Gaussian.HatArithmeticSupport
import TetraStereo.Gaussian.HatArithmeticIdeals
import TetraStereo.Gaussian.ScalarResidue

/-!
# Graviterra — the rank and support of operator polynomials

Once a graph passes the leading-unit test, each central polynomial has
the image of its largest-rank coefficient and the common kernel of all its
coefficients. It is bijective exactly when one coefficient is a unit.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Content

open Filter Function Set

def coefficients (S : System) [Module ℚ (Space S)] : Center S →+* AddMonoid.End (Space S) where
  toFun x := x.val.toAddMonoidHom
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  (U : AddMonoid.End (Space S))

include d hn in
theorem central_coefficient (x : Center S) : IsCentral (coefficients S x) :=
  (central_iff d hn _).mpr (represent d hn x)

def Formula (U : AddMonoid.End (Space S)) : Prop :=
  ∀ (m : ℕ) (a : Fin (m+1) → Center S),
    let T := evaluate (coefficients S) U a
    (∃ i, imageRank T = imageRank (a i).val ∧
      ∀ j, imageRank (a j).val ≤ imageRank (a i).val) ∧
    (∀ x, x ∈ range T ↔ ∃ i, x ∈ range (a i).val) ∧
    (∀ x, T x = 0 ↔ ∀ i, (a i).val x = 0) ∧
    (Bijective T ↔ ∃ i, IsUnit (a i))

include d hn in
theorem commutes (hu : HasGraph U) (x : Center S) : Commute (coefficients S x) U := by
  apply AddMonoidHom.ext
  intro z
  exact (central_coefficient d hn x).2 U hu z

include d hn in
theorem formula (hu : HasGraph U) (h : Leading (coefficients S) U) : Formula U := by
  exact law (coefficients S) U (imageRank (S := S)) (commutes d hn U hu)
    (fun x => ((valuation d hn).nil_iff x).mpr)
    (fun x => (core_unit x).mpr) (fun _ => Graviterra.Dyadic.bij_end)
    (fun x y => (rank_divisibility d hn x y).mpr)
    (fun _ _ e => congrArg weight e) h

#print axioms coefficients
#print axioms central_coefficient
#print axioms commutes
#print axioms formula

end Graviterra.Hat.Arithmetic.Content
