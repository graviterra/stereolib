import TetraStereo.Combinatorics.UniversalMolSpelling
import TetraStereo.Combinatorics.UniversalMolDecalinData
import TetraStereo.Combinatorics.UniversalMolPairs

/-! # Transport from the SDF graph to the two parsed fused-ring graphs -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolSpelling
open TetraStereo.OneCenter HexagonStrip MolDecalin

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Compare constitutional labels after materialization. Source spelling
of bracket H and the tetrahedral marks are checked separately. -/
def constitutional (a : AtomSpec) := (a.element, a.isotope?, a.charge, a.aromatic)

theorem labels (cis : Bool) : ∀ i : Fin (expanded cis).atomCount,
    ((expanded cis).atomAt? i).map constitutional =
      (graph.atomAt? (toSDF cis i)).map constitutional := by
  cases cis <;> decide +kernel

theorem bonds (cis : Bool) : ∀ i j : Fin (expanded cis).atomCount,
    (expanded cis).bondOrder i j = graph.bondOrder (toSDF cis i) (toSDF cis j) := by
  cases cis <;> decide +kernel

theorem carbon (cis : Bool) (i : Fin (expanded cis).atomCount) :
    (toSDF cis i).val < 10 ↔ i.val < 10 := by
  have h : ∀ j : Fin 28, (perm j).val < 10 ↔ j.val < 10 := by decide +kernel
  exact h (finCongr (size cis) i)

private theorem swap_order (m : RawMolecule) (i j : ℕ) :
    m.bondOrder i j = m.bondOrder j i := by
  by_cases h : i = j
  · subst j
    rfl
  simp [RawMolecule.bondOrder,h,Ne.symm h,max_comm]

/-- The distance test is specified on an ordered pair of indices. If the
permutation reverses their order, both indices belong to the same element
block, so the piecewise interval remains unchanged. -/
theorem pull_pairs (cis : Bool) (p : Atom → V) (h : MolPairs.Holds graph law p) :
    MolPairs.Holds (expanded cis) law (p ∘ toSDF cis) := by
  intro i j lt
  simp only [bonds, Function.comp_apply]
  rcases lt_or_gt_of_ne ((toSDF cis).injective.ne lt.ne) with direct|reverse
  · have e := h _ _ direct
    simpa only [law, carbon] using e
  · have e := h _ _ reverse
    rw [swap_order, norm_sub_rev] at e
    have same : i.val < 10 ↔ j.val < 10 := by
      exact ⟨fun hi => (carbon cis j).mp (lt_trans (Fin.lt_def.mp reverse)
        ((carbon cis i).mpr hi)), fun hj => lt_trans (Fin.lt_def.mp lt) hj⟩
    simpa only [law, carbon, same] using e

theorem no_direction (cis : Bool) :
    ((expanded cis).bonds.all fun b => b.kind.directional?.isNone) = true := by
  cases cis <;> decide +kernel

assert_kernel_only no_direction
assert_kernel_only labels
assert_kernel_only bonds
assert_kernel_only carbon
assert_kernel_only pull_pairs
end TetraStereo.Combinatorics.UniversalStereo.MolSpelling
