import TetraStereo.Combinatorics.UniversalMolClarSixFrameFold

/-! # A degree budget for lost probes and doubling of separators
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q H A B : ℂ[X]} {n : ℕ} {S : Finset ℂ}

theorem Descent.survive (d : Descent n P Q H A B) (u : Above S)
    (s : Silent P Q (folded n S)) :
    ∃ T ⊆ S, 2*S.card ≤ 2*T.card + H.natDegree ∧ Silent A B T := by
  let T := S.filter fun z => H.eval (root z) ≠ 0
  let D := S.filter fun z => ¬ H.eval (root z) ≠ 0
  have e : T.card + D.card = S.card := card_filter_add_card_filter_not _
  have a : Above (D.image root) := by
    intro z h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    exact root_above (u _ (mem_filter.mp m).1)
  have b : 2*(D.image root).card ≤ H.natDegree := by
    apply d.roots.cost d.live a
    intro z h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    exact not_ne_iff.mp (mem_filter.mp m).2
  rw [card_image_of_injective _ root_inj] at b
  refine ⟨T,filter_subset _ _,by omega,?_⟩
  intro z m
  obtain ⟨v,w⟩ := mem_filter.mp m
  have t := d.at_square w (s _ (mem_union_right _ (mem_image_of_mem _ v)))
  rwa [root_square] at t

theorem double_section (h : Strong n S) : RealSection (2*n) (folded (2*n) S) := by
  intro P Q p q r t f s
  obtain ⟨H,A,B,d⟩ := descend f (s.resonant p q) r t p q
  obtain ⟨T,u,w,e⟩ := d.survive h.above s
  have a := d.first
  have b := d.second
  have k := h.size
  by_cases z : H.natDegree = 0
  · have m : T = S := eq_of_subset_of_card_le u (by omega)
    rw [m] at e
    exact h.plane A B (by omega) (by omega) (d.reality z).1 (d.reality z).2 d.free e
  exact h.generic (max A.natDegree B.natDegree) T u (by omega)
    A B (le_max_left _ _) (le_max_right _ _) d.free e

theorem doubling (h : Strong n S) (v : 1 ≤ n) : ∃ T, Strong (2*n) T := by
  apply completion _ (folded_above _ h.above) (double_section h)
  rw [folded_count _ h.above,h.size]
  omega

assert_kernel_only doubling
end
end TetraStereo.Clar.Six.Frame
