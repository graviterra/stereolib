import TetraStereo.Combinatorics.UniversalMolClarSixEightAxis

/-! # Doubling the degree while keeping a deficit of two probes
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {m n l : ℕ} {D S T : Finset ℂ}

theorem lift_section (a : D ⊆ upright l) (b : n ≤ D.card) (h : Above S)
    (f : Flexible m S) (u : T ⊆ S) (p : n + 2*S.card ≤ 2*m + 1 + 2*T.card) :
    RealSection n (D ∪ T.image root) := by
  intro P Q w x y z g s
  have r := resonance a b (P := P) (Q := Q)
    (fun _ m => s _ (mem_union_left _ m)) w x
  obtain ⟨H,A,B,d,i,j⟩ := real_descent g r y z w x
  obtain ⟨V,q,v,t⟩ := d.survive (S := T) (fun _ e => h _ (u e))
    (again r fun _ e => s _ (mem_union_right _ e))
  have c := d.first
  have e := d.second
  exact f (max A.natDegree B.natDegree) V (q.trans u) (by omega)
    A B (le_max_left _ _) (le_max_right _ _) i j d.free t

theorem doubles (r : Robust m S) (j : 2 ≤ m) : ∃ T, Robust (2*m) T := by
  refine complete ?_ (folded_above (2*m) r.above) ?_ ?_
  · rw [folded_count _ r.above,r.size]
    omega
  · exact lift_section (n := 2*m) (Subset.refl _) (upright_card _).ge r.above r.flex (Subset.refl _) (by omega)
  intro z h
  rw [folded,erase_union_distrib]
  rcases mem_union.mp h with p|q
  · rw [erase_eq_of_notMem (disjoint_left.mp (upright_disjoint _ r.above) p)]
    exact lift_section (n := 2*m-1) (erase_subset _ _) (by rw [card_erase_of_mem p,upright_card])
      r.above r.flex (Subset.refl _) (by omega)
  rw [erase_eq_of_notMem (disjoint_right.mp (upright_disjoint _ r.above) q)]
  obtain ⟨w,t,rfl⟩ := mem_image.mp q
  rw [←image_erase root_inj]
  exact lift_section (n := 2*m-1) (Subset.refl _) (by rw [upright_card];omega) r.above r.flex
    (erase_subset _ _) (by rw [card_erase_of_mem t];omega)

assert_kernel_only lift_section
assert_kernel_only doubles
end
end TetraStereo.Clar.Six.Eight
