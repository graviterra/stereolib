import TetraStereo.Combinatorics.UniversalOrbitTensorInfinite
import TetraStereo.Combinatorics.UniversalOrbitTensorProgram

/-!
# One computation decides finite row rank over all fields

The formula for admitted prefixes may retain or discard dead states.
In the finite case the emitted table has exactly as many entries as
there are distinct rows. Its size controls rank from both directions.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Cardinal Submodule
variable {α β : Type} (R : Formula (α ⊕ β)) (f : Formula α)

def admitted (x : domain f) (y : β → ℝ) := y ∈ future R x.val

theorem rows_image :
    (range fun x => {y | admitted R f x y}) = future R '' domain f := by
  exact Set.range_restrict (future R) (domain f)

variable [DecidableEq α] [DecidableEq β] [Fintype α]
  {xs : List α} {ys : List β} (full : ∀ i, i ∈ xs) (right : ∀ j, j ∈ ys)
  (K : Type) [Field K]
include full right

theorem finite_rank_iff :
    FiniteDimensional K (span K (range (incidence (admitted R f) K))) ↔
      (messages xs ys R f).isSome = true := by
  rw [finite_rows_iff,rows_image,← lt_aleph0_iff_set_finite,messages_spec R f full right]
  cases messages xs ys R f with
  | none => exact iff_of_false aleph0_lt_continuum.not_gt (by decide)
  | some n => exact iff_of_true natCast_lt_aleph0 rfl

theorem program_rank :
    let E := span K (range (incidence (admitted R f) K))
    match (programM xs ys R f).out with
    | none => Module.rank K E = 𝔠
    | some bs => FiniteDimensional K E ∧ Module.finrank K E ≤ bs.length ∧
        bs.length ≤ 2 ^ Module.finrank K E := by
  have card := messages_spec R f full right
  rw [← rows_image] at card
  have size := programM_count xs ys R f
  have iff' := finite_rank_iff R f full right K
  dsimp only
  cases e : (programM xs ys R f).out with
  | none =>
    rw [e] at size
    rw [← size] at card iff'
    have inf : ¬ (range fun x => {y | admitted R f x y}).Finite := by
      rw [← lt_aleph0_iff_set_finite,card]
      exact aleph0_lt_continuum.not_gt
    exact (infinite_rank _ K inf).trans card
  | some bs =>
    rw [e] at size
    rw [← size] at card iff'
    have d := iff'.mpr rfl
    have upper := rank_span_le (R := K) (range (incidence (admitted R f) K))
    rw [row_card,card] at upper
    have lower := row_bound (admitted R f) K d
    change #(range fun x => {y | admitted R f x y}) = (bs.length : Cardinal) at card
    rw [Nat.card,card,Cardinal.toNat_natCast] at lower
    refine ⟨d,?_,lower⟩
    rw [Module.finrank]
    exact (Cardinal.toNat_le_toNat upper natCast_lt_aleph0).trans_eq (Cardinal.toNat_natCast _)

assert_kernel_only rows_image
assert_kernel_only finite_rank_iff
assert_kernel_only program_rank
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
