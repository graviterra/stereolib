import TetraStereo.Combinatorics.UniversalChoiceDualCone

/-! # Coefficients of a dimension-independent one-sided contact bound
The target carries sign s. The nominal output b includes this sign.
Measurements are squared distances, with the sup norm on errors. -/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

def Controls {I M : Type} [Fintype M] (edges : M → I × I) (target : I × I)
    (s : ℝ) (a : M → ℝ) (b K : ℝ) (w : M → ℝ) :=
  (∑ m, w m * a m) = b ∧ (∑ m, |w m|) ≤ K ∧ ∀ x : I → ℝ,
    s * (x target.1 - x target.2)^2 ≤ ∑ m, w m * (x (edges m).1 - x (edges m).2)^2

end TetraStereo.Combinatorics.Universal.Choice.Dual
