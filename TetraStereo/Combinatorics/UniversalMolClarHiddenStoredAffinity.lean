import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredMass

/-! # A single-copy affinity floor survives arbitrary interleaving -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {ok : (V → Z → R) → Prop} {k : ℕ}
  {L : (T × V → Z) → T × V → Z → R} {d : ℝ}

theorem parallel_affinity (h : Route.Policy k (parallel T ok) L)
    (P Q : (V → Z → R) → (V → Z) → ℝ)
    (np : ∀ F z, 0 ≤ P F z) (nq : ∀ F z, 0 ≤ Q F z) (p : 0 ≤ d)
    (low : ∀ H, Route.Policy k ok H →
      d ≤ Hidden.affinity (fun z => P (H z) z) (fun z => Q (H z) z)) :
    d ^ Fintype.card T ≤ Hidden.affinity
      (fun y => ∏ i, P (lane (L y) i) (lane y i))
      (fun y => ∏ i, Q (lane (L y) i) (lane y i)) := by
  have j := h.power_bound (fun F z => Real.sqrt (P F z) * Real.sqrt (Q F z))
    (fun _ _ => by positivity) p low
  refine j.trans_eq (sum_congr rfl fun y _ => ?_)
  dsimp only
  rw [prod_mul_distrib,Real.sqrt_prod _ (fun _ _ => np _ _),Real.sqrt_prod _ (fun _ _ => nq _ _)]

theorem parallel_common (h : Route.Policy k (parallel T ok) L)
    (P Q : (V → Z → R) → (V → Z) → ℝ)
    (np : ∀ F z, 0 ≤ P F z) (nq : ∀ F z, 0 ≤ Q F z) (p : 0 ≤ d)
    (low : ∀ H, Route.Policy k ok H → d ≤ ∑ z, min (P (H z) z) (Q (H z) z)) :
    d ^ Fintype.card T ≤ ∑ y, min
      (∏ i, P (lane (L y) i) (lane y i)) (∏ i, Q (lane (L y) i) (lane y i)) := by
  have j := h.power_bound (fun F z => min (P F z) (Q F z))
    (fun _ _ => le_min (np _ _) (nq _ _)) p low
  refine j.trans (sum_le_sum fun _ _ => le_min ?_ ?_)
  · exact prod_le_prod (fun _ _ => le_min (np _ _) (nq _ _)) (fun _ _ => min_le_left _ _)
  exact prod_le_prod (fun _ _ => le_min (np _ _) (nq _ _)) (fun _ _ => min_le_right _ _)

assert_kernel_only parallel_affinity
assert_kernel_only parallel_common

end
end TetraStereo.Clar.Hidden
