import TetraStereo.Combinatorics.UniversalMolPortDescent
import TetraStereo.Combinatorics.UniversalMolPortGap
import TetraStereo.Combinatorics.UniversalMolPortDegree

/-!
# Five returns per test through 8597 states

A polynomial optimal for reciprocal frequencies alone leaves open
a count difference of one. Any such discrepancy requires an orbit
of size two. Restricting to an index-two subgroup preserves parity.
This supplies the extra information that the moment bound lacks.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} [Fintype I] [DecidableEq I]

theorem five_sufficient (n : Fintype.card I ≤ 8597) : PartialSufficient I 5 := by
  apply FullCriterion.sufficient _ (by decide)
  exact parity_descent 5 fun _ _ _ p q h => five_gap p q n h

theorem five_bounded (p q : System A I) (n : Fintype.card I ≤ 8597) :
    (∀ ws, Joint.Short (Fintype.card I) 5 ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) :=
  (five_sufficient n).bounded p q

open Wire in
theorem five_subcubic (p q : System A I) (n : Fintype.card I ≤ 8597) :
    (∀ ws, Joint.Short (Fintype.card I) 5 ws →
      (∀ d ∈ degrees (layout ws), d ≤ 3) →
      Nat.card (closed p (layout ws)) = Nat.card (closed q (layout ws))) ↔
    ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  rw [← five_bounded p q n]
  simp only [closed_count]
  exact ⟨fun h ws s => h ws s (subcubic ws),fun h ws s _ => h ws s⟩

assert_kernel_only five_sufficient
assert_kernel_only five_bounded
assert_kernel_only five_subcubic
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

