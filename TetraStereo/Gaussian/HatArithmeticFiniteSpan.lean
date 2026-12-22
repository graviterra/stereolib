import TetraStereo.Gaussian.HatArithmeticOrbitSpan

/-!
# Graviterra — finite support in the additive orbit span

Every element of an algebraic orbit span uses finitely many original
vectors. Taking a topological closure is a separate operation.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {V I : Type} [AddCommGroup V]
  {P Q : Set (I → V)} (R : Type) [CommRing R] [Module R V]

theorem orbit_mono (h : P ⊆ Q) : orbitSpan R P ≤ orbitSpan R Q := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨x,hx,E,rfl⟩
  exact ⟨x,h hx,E,rfl⟩

theorem orbit_empty : orbitSpan R (∅ : Set (I → V)) = ⊥ := by
  unfold orbitSpan
  rw [show translates R (∅ : Set (I → V)) = ∅ by ext; simp [translates],
    AddSubgroup.closure_empty]

theorem orbit_union (P Q : Set (I → V)) :
    orbitSpan R (P ∪ Q) = orbitSpan R P ⊔ orbitSpan R Q := by
  have he : translates R (P ∪ Q) = translates R P ∪ translates R Q := by
    ext x
    constructor
    · rintro ⟨y,h|h,e⟩
      · exact Or.inl ⟨y,h,e⟩
      exact Or.inr ⟨y,h,e⟩
    rintro (⟨y,h,e⟩|⟨y,h,e⟩)
    · exact ⟨y,Or.inl h,e⟩
    exact ⟨y,Or.inr h,e⟩
  unfold orbitSpan
  rw [he,AddSubgroup.closure_union]

theorem orbit_finite {y} (hy : y ∈ orbitSpan R P) :
    ∃ F : Finset (I → V), (F : Set (I → V)) ⊆ P ∧ y ∈ orbitSpan R (F : Set (I → V)) := by
  classical
  change y ∈ AddSubgroup.closure (translates R P) at hy
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨z,hz,E,rfl⟩ := hx
    refine ⟨{z},by simpa using hz,?_⟩
    rw [Finset.coe_singleton]
    exact AddSubgroup.subset_closure
      (show E ∘ z ∈ translates R {z} from ⟨z,rfl,E,rfl⟩)
  | zero => exact ⟨∅,by simp,(orbitSpan R _).zero_mem⟩
  | add x y _ _ ih jh =>
    obtain ⟨F,hf,hx⟩ := ih
    obtain ⟨G,hg,hy⟩ := jh
    refine ⟨F ∪ G,?_,?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hf hg
    rw [Finset.coe_union,orbit_union]
    exact AddSubgroup.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩
  | neg x _ ih =>
    obtain ⟨F,hf,hx⟩ := ih
    exact ⟨F,hf,(orbitSpan R _).neg_mem hx⟩

#print axioms orbit_mono
#print axioms orbit_empty
#print axioms orbit_union
#print axioms orbit_finite

end Graviterra.Hat.Arithmetic.Extension
