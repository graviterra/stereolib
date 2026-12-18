import TetraStereo.Combinatorics.UniversalMolClarParitySphere

/-! # Exact minimum number of labelled probabilities

On a solid patch, almost-everywhere recovery up to phase and
conjugation requires and admits zero entries for at most one
drawing, two for two drawings, and 2n − 1 for n ≥ 3.
-/
namespace TetraStereo.Clar
open Finset Frame Comparison Parity Metric Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section

namespace Matching
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m k : ℕ}

theorem insufficient (c : Chart E) (n : 3 ≤ Fintype.card (Drawing E))
    (few : m ≤ 2 * Fintype.card (Drawing E) - 2) : ¬ Sufficient E m := by
  intro h
  have b := h.lower c
  unfold required at b
  split_ifs at b <;> omega

theorem insufficient_two (c : Chart E) (n : Fintype.card (Drawing E) = 2)
    (few : m < 2) : ¬ Sufficient E m := by
  intro h
  have b := h.lower c
  rw [n] at b
  exact Nat.not_le_of_gt few (show 2 ≤ m from b)

theorem Sufficient.mono (s : Sufficient E k) (b : k ≤ m) : Sufficient E m := by
  obtain ⟨A,f,g⟩ := s
  exact ⟨A,f.trans b,g⟩

theorem exact_panel {B : Finset Point} {c : Chart E} (h : Hex.Solid c B) :
    Sufficient E m ↔ required (Fintype.card (Drawing E)) ≤ m := by
  refine ⟨fun g => g.lower c,fun b => ?_⟩
  by_cases s : Fintype.card (Drawing E) ≤ 2
  · obtain ⟨A,f,g⟩ := at_most_two c s
    refine ⟨A,f.trans ?_,fun _ _ => Eventually.of_forall g⟩
    unfold required at b
    split_ifs at * <;> omega
  apply (panel_size h (by omega)).mono
  unfold required at b
  split_ifs at b <;> omega

theorem exact_numbered {B : Finset Point} {c : Chart E} (h : Hex.Solid c B)
    (n : Nat.card (Drawing E) = k) : Sufficient E m ↔ required k ≤ m := by
  rw [Nat.card_eq_fintype_card] at n
  rw [exact_panel h,n]

end Matching

theorem Patch28.optimalPanel {m : ℕ} : Matching.Sufficient Patch28.G.edge m ↔ 67 ≤ m :=
  Matching.exact_numbered Patch28.disk (k := 34)
    ((@Nat.card_eq_fintype_card _ _).trans Patch28.drawings)

theorem Patch50.optimalPanel {m : ℕ} : Matching.Sufficient Patch50.G.edge m ↔ 1359 ≤ m :=
  Matching.exact_numbered Patch50.disk (k := 680)
    ((@Nat.card_eq_fintype_card _ _).trans Patch50.drawings)

assert_kernel_only Matching.insufficient
assert_kernel_only Matching.insufficient_two
assert_kernel_only Matching.exact_panel
assert_kernel_only Patch28.optimalPanel
assert_kernel_only Patch50.optimalPanel
end
end TetraStereo.Clar
