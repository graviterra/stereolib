import TetraStereo.Combinatorics.UniversalMolClarSixEightPerturb

/-! # The moved anchor replaces any deleted square-root probe
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {z v : ℂ}

theorem preferred (a : 0 < z.im) (b : 0 < (z^2).im) : root (z^2) = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_square (z^2)) with h|h
  · exact h
  have y := root_above b
  rw [h,Complex.neg_im] at y
  linarith

theorem spare (r : z ∈ window) (a : 0 < z.im) (b : 0 < (z^2).im) (u : v ∈ packet) :
    RealSection 6 (insert z (core.erase (root v))) := by
  have g := preferred a b
  have e : z^2 ∉ packet := fun h => r.1.1.1
    (mem_union_right _ (g ▸ mem_image_of_mem root h))
  let T := insert (z^2) (packet.erase v)
  have w : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun h => e (mem_erase.mp h).2),card_erase_of_mem u,packet_size]
  have d : Above T := by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · exact b
    exact packet_above _ (mem_erase.mp h).2
  have c : Correct (points (z^2)) := r.1.1.2
  have q := c.flexible ((insert_subset_insert _ (erase_subset _ _)).trans (packet_choices _)) w d
  have y : root v ∉ column := disjoint_right.mp
    ((upright_disjoint 7 packet_above).mono_left column_subset) (mem_image_of_mem _ u)
  have l : insert z (core.erase (root v)) = column ∪ T.image root := by
    rw [core,erase_union_distrib,erase_eq_of_notMem y,←image_erase root_inj,
      show T = insert (z^2) (packet.erase v) from rfl,image_insert,g,union_insert]
  rw [l]
  exact lift_section column_subset column_count.ge d q (Subset.refl _) (by omega)

assert_kernel_only spare
end
end TetraStereo.Clar.Six.Eight
