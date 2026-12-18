import TetraStereo.Combinatorics.UniversalMolClarSixDoubleLevel

/-! # Genericity while preserving all zero-, one- and two-deletion conditions
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {D : Type*} [TopologicalSpace D] {n : ℕ} {a : Bool} {S : Finset ℂ}

theorem open_if (p : Prop) (f : D → Prop) (e : p → IsOpen {x | f x}) :
    IsOpen {x | p → f x} := by
  by_cases q : p
  · simpa [q] using e q
  simp [q]

theorem Level.general (w : Level n a S) :
    ∃ T : Finset ℂ, T.card = S.card ∧ Generic T ∧ Level n a T := by
  let A := {Z : S → ℂ | ∀ i, 0 < (Z i).im} ∩
    {Z : S → ℂ | ∀ I : Finset S, ∀ l h : Bool, S.card ≤ I.card+l.toNat+h.toNat →
      Check n a l h (I.image Z)}
  have o : IsOpen A := by
    unfold A
    apply (above_open S).inter
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun I => ?_
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun l => ?_
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun h => open_if _ _ fun _ => check_open n a l h I
  have p : (fun i : S => i.val) ∈ A := by
    refine ⟨fun i => w.above _ i.property,fun I l h e => w.atList _ ?_ l h ?_⟩
    · intro z g
      obtain ⟨i,_,rfl⟩ := mem_image.mp g
      exact i.property
    rwa [card_image_of_injective _ Subtype.val_injective]
  obtain ⟨Z,g,b,t⟩ := general_dense.exists_mem_open o ⟨_,p⟩
  change General Z at g
  have size : (univ.image Z).card = S.card := by
    rw [card_image_of_injective _ g.inj_points,card_univ,Fintype.card_coe]
  refine ⟨univ.image Z,size,generic_image g,?_,?_⟩
  · intro z d
    obtain ⟨j,_,rfl⟩ := mem_image.mp d
    exact b j
  intro U u l h e
  let I := univ.filter fun i => Z i ∈ U
  have r : I.image Z = U := by
    ext z
    constructor
    · intro m
      obtain ⟨i,d,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp d).2
    intro m
    obtain ⟨i,d,rfl⟩ := mem_image.mp (u m)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨d,m⟩)
  rw [size,←r,card_image_of_injective _ g.inj_points] at e
  exact r ▸ t I l h e

assert_kernel_only Level.general
end
end TetraStereo.Clar.Six.Double
