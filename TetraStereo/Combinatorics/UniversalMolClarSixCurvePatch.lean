import TetraStereo.Combinatorics.UniversalMolClarSixCurvePrice

/-! # Fixed and adaptive costs on the 50-site patch
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Matching Support Patch50

theorem patch_basis :
    ∃ R : Sites Idx → Dial, cost univ.toList R < 680 ∧
      Recovers R (spanMap G.edge) 680 ∧ Uniform G.edge R 680 := by
  obtain ⟨R,v,b⟩ := matching_curve chart drawings (by decide)
  exact ⟨R,v,b,uniform chart b⟩

theorem patch_upper : Adequate G.edge 1357 := enough chart drawings (by decide)

theorem patch_lower {k : ℕ} (h : Adequate G.edge k) : 1190 ≤ k := by
  obtain ⟨B,v⟩ := h.menu
  simpa using Menu.patch_product_lower (W := B) v

def minimum : ℕ := Nat.find (show ∃ k, Adequate G.edge k from ⟨_,patch_upper⟩)

theorem optimal : IsLeast {k | Adequate G.edge k} minimum := by
  let e := (show ∃ k, Adequate G.edge k from ⟨_,patch_upper⟩)
  exact ⟨Nat.find_spec e,fun _ h => Nat.find_min' e h⟩

theorem patch_range : 1190 ≤ minimum ∧ minimum ≤ 1357 :=
  ⟨patch_lower optimal.1,optimal.2 patch_upper⟩

/-- The extra hypothesis is the same external nonimmersion consequence
used in Menu.conditional_1341. The upper bound has no such dependency. -/
theorem patch_conditional (ext : ¬Menu.Nonsingular 680 680 1341) :
    1341 ≤ minimum ∧ minimum ≤ 1357 := by
  obtain ⟨B,v⟩ := Adequate.menu optimal.1
  exact ⟨by simpa using Menu.conditional_1341 ext v,patch_range.2⟩

assert_kernel_only patch_basis
assert_kernel_only patch_range
assert_kernel_only patch_conditional
end
end TetraStereo.Clar.Six.Curve
