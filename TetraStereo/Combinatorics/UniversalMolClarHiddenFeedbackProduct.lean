import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackLocal

/-! # A tensor product of binary postprocessings is stochastic -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Feedback

theorem prod_dist {n : ℕ} {T : Fin n → Bool → ℝ}
    (h : ∀ i, Distribution (T i)) :
    Distribution (fun c : Fin n → Bool => ∏ i, T i (c i)) := by
  refine ⟨fun _ => prod_nonneg (fun i _ => (h i).1 _),?_⟩
  rw [←Fintype.prod_sum]
  exact prod_eq_one fun i _ => (h i).2

theorem prod_distribution {n : ℕ} (T U : Fin n → Bool → ℝ) (a : ℝ) :
    (∑ c : Fin n → Bool, ((∏ i, T i (c i)) * a) * ∏ i, U i (c i)) =
      (∏ i, ∑ d, T i d * U i d) * a := by
  rw [Fintype.prod_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib,mul_right_comm]

assert_kernel_only prod_dist
assert_kernel_only prod_distribution

end Feedback

end
end TetraStereo.Clar.Hidden
