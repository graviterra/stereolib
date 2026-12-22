import TetraStereo.Gaussian.HatArithmeticFrame
import Mathlib.Data.Fintype.BigOperators

/-!
# Graviterra — natural coordinate changes and their graphs

A natural coordinate change is linear over the scalar ring and commutes
with every endomorphism applied componentwise. Its graph admits a finite
scalar presentation. Reindexing the list of coordinates is natural.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem Natural.graph [Fintype I] (u : V) (l : V →ₗ[R] R) (hu : l u = 1)
    {E : (I → V) ≃ₗ[R] (I → V)} (h : Natural E) :
    Equations R {v : I ⊕ I → V | v ∘ Sum.inr = E (v ∘ Sum.inl)} := by
  classical
  obtain ⟨A,hA⟩ := matrix_of_natural u l hu E h
  let B : I → I ⊕ I → R := fun i => Sum.elim (A i) (fun j => if j = i then -1 else 0)
  have hB (v : I ⊕ I → V) (i : I) : row v (B i) = E (v ∘ Sum.inl) i - v (Sum.inr i) := by
    rw [hA]
    simp [row,B,Fintype.sum_sum_type,ite_smul,sub_eq_add_neg]
  refine ⟨fun j => B (Sum.elim id id j),fun v => ?_⟩
  constructor
  · intro hv j
    rw [hB]
    exact sub_eq_zero.mpr (congrFun hv _).symm
  intro hv
  funext i
  have he : row v (B i) = 0 := hv (Sum.inl i)
  rw [hB] at he
  exact (sub_eq_zero.mp he).symm

def permute (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (e : I ≃ I) :
    (I → V) ≃ₗ[R] (I → V) where
  toFun x := x ∘ e
  invFun y := y ∘ e.symm
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Natural.symm {E : (I → V) ≃ₗ[R] (I → V)} (he : Natural E) : Natural E.symm := by
  intro T x
  apply E.injective
  rw [E.apply_symm_apply,he T,E.apply_symm_apply]

theorem Natural.trans {E F : (I → V) ≃ₗ[R] (I → V)} (he : Natural E)
    (hf : Natural F) : Natural (E.trans F) := by
  intro T x
  exact (congrArg F (he T x)).trans (hf T (E x))

theorem Natural.permute (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (e : I ≃ I) :
    Natural (Extension.permute R V e) := fun _ _ => rfl

#print axioms Natural.graph
#print axioms Natural.symm
#print axioms Natural.trans
#print axioms Natural.permute

end Graviterra.Hat.Arithmetic.Extension
