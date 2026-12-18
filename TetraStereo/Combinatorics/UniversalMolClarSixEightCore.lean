import TetraStereo.Combinatorics.UniversalMolClarSixEightTangent

/-! # Seven imaginary probes before a one-point perturbation
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Complex

def column := (upright 7).erase I

def core := column ∪ packet.image root

theorem first : I ∈ upright 7 :=
  mem_image.mpr ⟨⟨0,by decide⟩,mem_univ _,by simp⟩

theorem column_count : column.card = 6 := by
  rw [column,card_erase_of_mem first,upright_card]

theorem column_subset : column ⊆ upright 7 := erase_subset _ _

theorem core_count : core.card = 10 := by
  rw [core,card_union_of_disjoint
    ((upright_disjoint 7 packet_above).mono_left column_subset),
    column_count,card_image_of_injective _ root_inj,packet_size]

theorem core_above : Above core :=
  fun _ h => folded_above 7 packet_above _ (union_subset_union column_subset (Subset.refl _) h)

theorem core_six : RealSection 6 core :=
  lift_section column_subset column_count.ge packet_above packet_flex
    (Subset.refl _) (by omega)

theorem full : insert I core = folded 7 packet := by
  rw [core,column,←insert_union,insert_erase first,folded]

theorem top : RealSection 7 (insert I core) := by
  rw [full]
  exact lift_section (Subset.refl _) (upright_card _).ge packet_above packet_flex
    (Subset.refl _) (by omega)

theorem cut {z : ℂ} (h : z ∈ column) : RealSection 6 (insert I (core.erase z)) := by
  obtain ⟨n,e⟩ := mem_erase.mp h
  rw [←erase_insert_of_ne n.symm,full,folded,erase_union_distrib,
    erase_eq_of_notMem (disjoint_left.mp (upright_disjoint _ packet_above) e)]
  exact lift_section (erase_subset _ _) (by rw [card_erase_of_mem e,upright_card])
    packet_above packet_flex (Subset.refl _) (by omega)

assert_kernel_only top
assert_kernel_only cut
end
end TetraStereo.Clar.Six.Eight
