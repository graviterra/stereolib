import TetraStereo.Combinatorics.UniversalMolClarSixRankMatching

/-! # A fourth saving for fixed supplements in a binary family
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame Eight Master
variable {r : ℕ} {I H : Type*} [Fintype I] [Fintype H]
  {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H}

theorem section_exists (p : 2 ≤ alpha r) :
    ∃ S : Finset ℂ, S.card = 2*(8*r+8)-7 ∧ RealSection (8*r+7) S := by
  obtain ⟨T,t,a,h⟩ := Double.family p
  refine ⟨folded (8*r+7) T,?_,?_⟩
  · rw [folded_count _ a]
    omega
  exact lift_section (n := 8*r+7) (Subset.refl _) (upright_card _).ge
    a h (Subset.refl _) (by omega)

theorem price_range (p : 2 ≤ alpha r) : 7*(8*r+8) < 4*(2*(8*r+8)-7) := by
  have u : 3 ≤ r := by
    by_contra! h
    have e : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases e with rfl|rfl|rfl <;> revert p <;> decide
  omega

theorem supplement (p : 2 ≤ alpha r) (a : RealBasis F) (i : Function.Injective F)
    (q : Fintype.card I = 8*r+8) : LocalSupplement F (2*(8*r+8)-7) := by
  obtain ⟨S,e,h⟩ := section_exists p
  apply (criterion a i (by rw [q];exact price_range p)).mpr
  exact section_menu a i h q e

open Quantum Inertia Matching Support Patch50
variable [DecidableEq I] {E : I → I → Prop}

theorem matching (p : 2 ≤ alpha r) (c : Chart E)
    (q : Fintype.card (Drawing E) = 8*r+8) : Adequate E (2*(8*r+8)-7) := by
  apply (matching_local c (by rw [q];exact price_range p)).mpr
  exact supplement p (Bethe.span_real E) (synthesize_inj c) q

theorem patch_short : Adequate G.edge 1353 :=
  matching (r := 84) (by decide) chart drawings

theorem patch_range : 1190 ≤ Curve.minimum ∧ Curve.minimum ≤ 1353 :=
  ⟨Curve.patch_range.1,Curve.optimal.2 patch_short⟩

theorem patch_gap {R : Sites Idx → Dial} (w : Bethe.Fits R (spanMap G.edge) 680)
    {S : Finset ℝ} (s : Bethe.Sufficient G.edge R S) :
    Curve.minimum + 4 ≤ S.card := by
  have t : 1357 ≤ S.card := (Bethe.matching_iff (a := 678) chart w S).mp s
  exact le_trans (Nat.add_le_add_right patch_range.2 4) t

theorem patch_conditional (h : ¬Menu.Nonsingular 680 680 1341) :
    1341 ≤ Curve.minimum ∧ Curve.minimum ≤ 1353 :=
  ⟨(Curve.patch_conditional h).1,patch_range.2⟩

assert_kernel_only section_exists
assert_kernel_only supplement
assert_kernel_only matching
assert_kernel_only patch_short
assert_kernel_only patch_range
assert_kernel_only patch_gap
assert_kernel_only patch_conditional
end
end TetraStereo.Clar.Six.Rank
