import TetraStereo.Combinatorics.UniversalMolClarSixBetheMatching

/-! # Sharp fixed-line threshold and exact Hamming distance for the 50-site patch
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Matching Support Patch50

/-- A single fixed curve witnesses the threshold for every finite panel.
The threshold concerns only these shifted-line settings. -/
theorem patch_line :
    ∃ R : Sites Idx → Dial, Fits R (spanMap G.edge) 680 ∧
      (∀ S : Finset ℝ, Bethe.Sufficient G.edge R S ↔ 1357 ≤ S.card) ∧
      (∀ S : Finset ℝ, IsLeast (AmbientDistances G.edge R S) (S.card - 1356)) := by
  obtain ⟨R,w⟩ := span_fits (a := 678) chart drawings
  exact ⟨R,w,matching_iff (a := 678) chart w,
    matching_distance (a := 678) chart w⟩

/-- Every one of the 1357 prescribed complex-line readings is indispensable
within this particular panel, even given all real product readings. -/
theorem patch_deletion :
    ∃ R : Sites Idx → Dial, ∃ S : Finset ℝ, S.card = 1357 ∧
      Bethe.Sufficient G.edge R S ∧ ∀ z ∈ S, ¬Bethe.Sufficient G.edge R (S.erase z) := by
  obtain ⟨R,_,h,_⟩ := patch_line
  let S := univ.image (fun j : Fin 1357 => point j.val)
  have q : S.card = 1357 := by
    unfold S
    rw [card_image_of_injective _ (point_inj _),card_univ,Fintype.card_fin]
  refine ⟨R,S,q,(h S).mpr q.ge,fun z u => ?_⟩
  rw [h,card_erase_of_mem u,q]
  decide

assert_kernel_only patch_line
assert_kernel_only patch_deletion
end
end TetraStereo.Clar.Six.Bethe
