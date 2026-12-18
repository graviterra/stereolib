import TetraStereo.Combinatorics.UniversalMolClarSixEightFlexible

/-! # Completion of simultaneous real separators
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {S : Finset ℂ} {m : ℕ}

theorem complete (a : S.card = 2*m-3) (v : Above S) (h : RealSection m S)
    (e : ∀ z ∈ S, RealSection (m-1) (S.erase z)) : ∃ T, Robust m T := by
  let A := {Z : S → ℂ | ∀ i, 0 < (Z i).im} ∩
    {Z : S → ℂ | RealSection m (univ.image Z)} ∩
    {Z : S → ℂ | ∀ i, RealSection (m-1) ((univ.erase i).image Z)}
  have o : IsOpen A := by
    unfold A
    apply ((above_open S).inter (section_open m univ)).inter
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => section_open (m-1) (univ.erase i)
  have p : (fun i : S => i.val) ∈ A := by
    refine ⟨⟨fun j => v _ j.property,by simpa using h⟩,fun j => ?_⟩
    rw [image_erase Subtype.val_injective]
    simpa using e j.val j.property
  obtain ⟨Z,g,⟨b,c⟩,r⟩ := general_dense.exists_mem_open o ⟨_,p⟩
  change General Z at g
  have q : (univ.image Z).card = 2*m-3 := by
    rw [card_image_of_injective _ g.inj_points,card_univ,Fintype.card_coe,a]
  refine ⟨univ.image Z,q,?_,flexible q c ?_ (fun _ _ => g.exclude)⟩
  · intro z d
    obtain ⟨j,_,rfl⟩ := mem_image.mp d
    exact b j
  intro z d
  obtain ⟨j,_,rfl⟩ := mem_image.mp d
  rw [←image_erase g.inj_points]
  exact r j

theorem insert_open (m : ℕ) (S : Finset ℂ) :
    IsOpen {z : ℂ | RealSection m (insert z S)} := by
  let r := fun (z : ℂ) (j : Option S) => j.elim z Subtype.val
  have o : Continuous r := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_id
    exact continuous_const
  have a (z : ℂ) : univ.image (r z) = insert z S := by
    ext w
    constructor
    · rintro h
      obtain ⟨(_|i),_,rfl⟩ := mem_image.mp h
      · exact mem_insert_self _ _
      exact mem_insert_of_mem i.property
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    exact mem_image.mpr ⟨some ⟨w,h⟩,mem_univ _,rfl⟩
  have e : {z : ℂ | RealSection m (insert z S)} =
      r ⁻¹' {Z | RealSection m (univ.image Z)} := by
    ext z
    simp [a]
  rw [e]
  exact (section_open m univ).preimage o

assert_kernel_only complete
assert_kernel_only insert_open
end
end TetraStereo.Clar.Six.Eight
