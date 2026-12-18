import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredAffinity

/-! # Exact Hellinger floor under arbitrary interleaving of stored copies -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I T Z : Type*} [Fintype I] [Fintype T] [DecidableEq T] [Fintype Z]
  {ok : (Sites I → Z → Bra) → Prop} {k n : ℕ} {v w : Bits I → ℂ}
  {L : (T × Sites I → Z) → T × Sites I → Z → Bra} {r : Bool}

theorem stored_affinity (h : Route.Policy k (parallel T ok) L)
    {d : ℝ} (p : 0 ≤ d) (low : ∀ H, Route.Policy k ok H →
      d ≤ Hidden.affinity (pathTable H v) (pathTable H w)) :
    d ^ Fintype.card T ≤ Hidden.affinity (storedTable L v) (storedTable L w) :=
  parallel_affinity h (fun F => table F v) (fun F => table F w)
    (fun _ _ => Complex.normSq_nonneg _) (fun _ _ => Complex.normSq_nonneg _) p low

theorem stored_tv (h : Route.Policy k (parallel T ok) L)
    (u : ∀ F, ok F → ∀ i, Frame (F i)) (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1) {d : ℝ} (p : d ≤ 1)
    (low : ∀ H, Route.Policy k ok H → variation (pathTable H v) (pathTable H w) ≤ d) :
    variation (storedTable L v) (storedTable L w) ≤ 1 - (1-d)^Fintype.card T := by
  have a := parallel_common h (fun F => table F v) (fun F => table F w)
    (fun _ _ => Complex.normSq_nonneg _) (fun _ _ => Complex.normSq_nonneg _) (sub_nonneg.mpr p)
  have b : (1-d)^Fintype.card T ≤ ∑ y, min (storedTable L v y) (storedTable L w y) := by
    refine a (fun H e => ?_)
    exact le_trans (sub_le_sub_left (low H e) _)
      (overlap_mass (path_dist e u hv) (path_dist e u hw)).symm.le
  rw [overlap_mass (stored_dist h u hv) (stored_dist h u hw)] at b
  linarith

theorem AdaptivePauli.stored {E : I → I → Prop} {Z : Type} [Fintype Z]
    {L : (T × Sites I → Z) → T × Sites I → Z → Bra}
    (e : AdaptivePauli E n v w) (h : Route.Policy k (parallel T (PauliRows r)) L) :
    (1-branchMass r n)^Fintype.card T ≤ Hidden.affinity (storedTable L v) (storedTable L w) := by
  refine stored_affinity h (sub_nonneg.mpr (branchMass_le _ _)) (fun H a => ?_)
  have m := e.pauli_loss r H a
  rw [rootLoss_eq (path_dist a (fun _ g => g.1) e.first.2.2.1)
    (path_dist a (fun _ g => g.1) e.second.2.2.1)] at m
  linarith

assert_kernel_only stored_affinity
assert_kernel_only stored_tv
assert_kernel_only AdaptivePauli.stored

end
end TetraStereo.Clar.Hidden
