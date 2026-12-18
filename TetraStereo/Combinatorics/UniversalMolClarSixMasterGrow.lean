import TetraStereo.Combinatorics.UniversalMolClarSixMasterOpen

/-! # Simultaneous replacement by the tangent at zero
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {m : ℕ} {S : Finset ℂ}

structure Grow (m : ℕ) (S : Finset ℂ) : Prop where
  above : Above S
  plane : RealSection m S
  edge : ∀ z ∈ S, Pencil m (S.erase z)

theorem Grow.generic (h : Grow m S) : ∃ T : Finset ℂ, T.card = S.card ∧
    Generic T ∧ Grow m T := by
  let A := {Z : S → ℂ | ∀ i, 0 < (Z i).im} ∩
    {Z : S → ℂ | RealSection m (univ.image Z)} ∩
    {Z : S → ℂ | ∀ i, Pencil m ((univ.erase i).image Z)}
  have o : IsOpen A := by
    unfold A
    apply ((above_open S).inter (section_open m univ)).inter
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => pencil_open m (univ.erase i)
  have p : (fun i : S => i.val) ∈ A := by
    refine ⟨⟨fun j => h.above _ j.property,by simpa using h.plane⟩,fun j => ?_⟩
    rw [image_erase Subtype.val_injective]
    simpa using h.edge j.val j.property
  obtain ⟨Z,g,⟨b,c⟩,r⟩ := general_dense.exists_mem_open o ⟨_,p⟩
  change General Z at g
  refine ⟨univ.image Z,?_,generic_image g,?_,c,?_⟩
  · rw [card_image_of_injective _ g.inj_points,card_univ,Fintype.card_coe]
  · intro z d
    obtain ⟨j,_,rfl⟩ := mem_image.mp d
    exact b j
  intro z d
  obtain ⟨j,_,rfl⟩ := mem_image.mp d
  rw [←image_erase g.inj_points]
  exact r j

theorem Grow.robust (h : Grow m S) (p : 0 < m) (s : S.card = 2*m-3) :
    ∃ T, Robust m T :=
  complete s h.above h.plane fun _ a => (h.edge _ a).lower p

theorem Grow.radius (h : Grow m S) : ∃ r : ℝ, 0 < r ∧
    ∀ q : ℂ, ‖q‖ < r → 0 < q.im → ∀ t ∈ S, RealSection m (insert q (S.erase t)) := by
  let A := {q : ℂ | ∀ t : S, Avoid m (S.erase t.val) q}
  have o : IsOpen A := by
    unfold A
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun t => moving_open m (S.erase t.val)
  have p : (0 : ℂ) ∈ A := fun t => origin_iff.mp (h.edge _ t.property)
  obtain ⟨r,u,v⟩ := Metric.isOpen_iff.mp o 0 p
  refine ⟨r,u,fun q a b t e => ?_⟩
  have g : q ∈ A := v (by simpa using a)
  exact (g ⟨t,e⟩).separate b

assert_kernel_only Grow.generic
assert_kernel_only Grow.robust
assert_kernel_only Grow.radius
end
end TetraStereo.Clar.Six.Master
