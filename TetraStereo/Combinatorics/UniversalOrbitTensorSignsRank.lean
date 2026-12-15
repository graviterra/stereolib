import TetraStereo.Combinatorics.UniversalOrbitTensorSigns
import TetraStereo.Combinatorics.UniversalOrbitTensorRank

/-!
# The marked sign matrix over an arbitrary field

One independent binary choice per split component determines the
rank, provided the signs are consistent. Sign inconsistencies give
the zero matrix. The field need not have characteristic two.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
variable {n : ℕ}

theorem apart_rank (E : Edges n) (L : Fin n → Bool) (K : Type) [Field K]
    (h : ∃ d, good E d) :
    (Cut.incidence (apart E L) K).rank = 2 ^ Nat.card ↥(crossed E L) :=
  (Cut.rank_eq _ K (apart_rect E L)).trans (rowSupport_count E L h)

theorem apart_rank_zero (E : Edges n) (L : Fin n → Bool) (K : Type) [Field K]
    (h : ¬ ∃ d, good E d) :
    (Cut.incidence (apart E L) K).rank = 0 := by
  rw [Cut.rank_eq _ K (apart_rect E L)]
  change Nat.card ↥(rowSupport E L) = _
  rw [rowSupport_empty E L h]
  simp

theorem apart_rank_detects (E : Edges n) (L : Fin n → Bool) (K : Type) [Field K] :
    (Cut.incidence (apart E L) K).rank ≠ 0 ↔ ∃ d, good E d := by
  constructor
  · exact fun ne => of_not_not fun h => ne (apart_rank_zero E L K h)
  intro h
  rw [apart_rank E L K h]
  exact pow_ne_zero _ (by decide)

assert_kernel_only apart_rank
assert_kernel_only apart_rank_zero
assert_kernel_only apart_rank_detects
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
