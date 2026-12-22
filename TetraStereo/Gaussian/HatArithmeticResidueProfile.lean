import TetraStereo.Gaussian.HatArithmeticResidueCount
import TetraStereo.Gaussian.HatArithmeticChain

/-!
# Graviterra — residue classification without topology

For a module satisfying `Split R V` with a free direct summand, suppose
R carries a spherically complete truncated valuation detecting divisibility
and admits a residue field map. The residue test at all vectors classifies
one invariant additive subgroup at a time, up to an invertible natural
coordinate change. No topology on the module is required.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Set Function

variable {R V I k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
  (H : Split R V)

include H in
theorem parts_chain {A B : Set V} (ha : Part R A) (hb : Part R B) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact Or.inl h
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp h
  refine Or.inr (fun y hy => ?_)
  rcases H.reach_total x y with ⟨T,rfl⟩|⟨T,rfl⟩
  · exact ha.2 T _ hx
  exact (he (hb.2 T _ hy)).elim

variable [Fintype I] (w : Valued R) (detect : ∀ a b, w.v a ≤ w.v b → a ∣ b)
  (sph : w.Spherical) (u : V) (l : V →ₗ[R] R) (hu : l u = 1)
  (φ : R →+* k) (sur : Surjective φ) (unit : ∀ a, φ a ≠ 0 → IsUnit a)

include H w detect sph u l hu sur unit

theorem normal_form (P : AddSubgroup (I → V)) (hp : Invariant R (P : Set (I → V))) :
    ∃ (E : (I → V) ≃ₗ[R] (I → V)) (K : I → Set V),
      Natural E ∧ (∀ i, Part R (K i)) ∧ (∀ x, x ∈ P ↔ ∀ i, E x i ∈ K i) ∧
      ∀ x, score φ (P : Set (I → V)) x = Nat.card {i // x ∈ K i} := by
  obtain ⟨E,K,hE,hK,he⟩ := full_product H w detect sph P hp
  exact ⟨E,K,hE,hK,he,fun x => (score_invariant φ u l hu sur hE
    (P := (P : Set (I → V))) (Q := rectangle K) he x).trans (score_rectangle φ sur unit K x hK)⟩

theorem residue_profile (P Q : AddSubgroup (I → V))
    (hp : Invariant R (P : Set (I → V))) (hq : Invariant R (Q : Set (I → V))) :
    (∃ E : (I → V) ≃ₗ[R] (I → V), Natural E ∧ ∀ x, x ∈ P ↔ E x ∈ Q) ↔
      ∀ x, score φ (P : Set (I → V)) x = score φ (Q : Set (I → V)) x := by
  constructor
  · rintro ⟨E,hE,he⟩
    exact score_invariant φ u l hu sur hE he
  intro same
  obtain ⟨E,K,hE,hK,he,sk⟩ := normal_form H w detect sph u l hu φ sur unit P hp
  obtain ⟨F,L,hF,hL,hf,sl⟩ := normal_form H w detect sph u l hu φ sur unit Q hq
  have parts (i) : Part R (Sum.elim K L i) := by
    cases i with
    | inl j => exact hK j
    | inr j => exact hL j
  obtain ⟨e,hs⟩ := Chain.recover K L (fun i j => parts_chain H (parts i) (parts j))
    (fun i => ⟨0,(parts i).1⟩) (fun x => (sk x).symm.trans ((same x).trans (sl x)))
  refine ⟨E.trans ((permute R V e.symm).trans F.symm),
    hE.trans ((Natural.permute _ _ _).trans hF.symm),fun x => ?_⟩
  rw [he,hf]
  change _ ↔ ∀ i, F (F.symm (E x ∘ e.symm)) i ∈ L i
  rw [F.apply_symm_apply]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hs,Function.comp_apply,e.symm_apply_apply]
    exact h i
  intro h i
  have t := h (e i)
  rwa [hs,Function.comp_apply,e.symm_apply_apply] at t

#print axioms parts_chain
#print axioms normal_form
#print axioms residue_profile

end Graviterra.Hat.Arithmetic.Extension
