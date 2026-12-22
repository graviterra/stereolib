import TetraStereo.Gaussian.HatArithmeticColumns
import TetraStereo.Gaussian.HatArithmeticNatural
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Graviterra — residue tests for arbitrary predicates

For a vector x, collect all residue columns represented by coefficients
c with (c_i x) in the predicate. The dimension of their span over the
residue field is invariant under invertible natural coordinate changes.
This construction needs no arithmetic rank or closedness of the predicate.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Set Function

variable {R V I k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k] (φ : R →+* k)

def directions (P : Set (I → V)) (x : V) : Set (I → k) :=
  {b | ∃ c : I → R, column c x ∈ P ∧ φ ∘ c = b}

def score (P : Set (I → V)) (x : V) :=
  Module.finrank k (Submodule.span k (directions φ P x))

variable [Fintype I]

def matrix (A : I → I → R) : (I → k) →ₗ[k] (I → k) where
  toFun b i := ∑ j, φ (A i j) * b j
  map_add' b c := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def transform (A : I → I → R) (c : I → R) (i : I) := ∑ j, A i j * c j

lemma reduce_matrix (A : I → I → R) (c : I → R) :
    matrix φ A (φ ∘ c) = φ ∘ transform A c := by
  funext i
  change (∑ j, φ (A i j) * φ (c j)) = φ (∑ j, A i j * c j)
  simp only [map_sum,map_mul]

lemma column_matrix {A : I → I → R} {E : (I → V) ≃ₗ[R] (I → V)}
    (h : ∀ x i, E x i = row x (A i)) (c : I → R) (x : V) :
    E (column c x) = column (transform A c) x := by
  funext i
  rw [h]
  change (∑ j, A i j • c j • x) = (∑ j, A i j * c j) • x
  simp only [Finset.sum_smul,mul_smul]

variable (u : V) (l : V →ₗ[R] R) (hu : l u = 1) (sur : Surjective φ)
include u l hu sur

theorem residual_coordinates {E : (I → V) ≃ₗ[R] (I → V)} (he : Natural E) :
    ∃ F : (I → k) ≃ₗ[k] (I → k),
      ∀ (P Q : Set (I → V)), (∀ x, x ∈ P ↔ E x ∈ Q) →
        ∀ x, F '' directions φ P x = directions φ Q x := by
  obtain ⟨A,hA⟩ := matrix_of_natural u l hu E he
  obtain ⟨B,hB⟩ := matrix_of_natural u l hu E.symm he.symm
  have inj : Injective (fun c : I → R => column c u) := by
    intro c d h
    funext i
    have e : l (c i • u) = l (d i • u) := congrArg l (congrFun h i)
    simpa only [map_smul,smul_eq_mul,hu,mul_one] using e
  have ba (c : I → R) : transform B (transform A c) = c := by
    apply inj
    change column _ u = column _ u
    rw [← column_matrix hB,← column_matrix hA,E.symm_apply_apply]
  have ab (c : I → R) : transform A (transform B c) = c := by
    apply inj
    change column _ u = column _ u
    rw [← column_matrix hA,← column_matrix hB,E.apply_symm_apply]
  have lift (b : I → k) : ∃ c, φ ∘ c = b := by
    choose c hc using fun i => sur (b i)
    exact ⟨c,funext hc⟩
  let F : (I → k) ≃ₗ[k] (I → k) :=
    { matrix φ A with
      invFun := matrix φ B
      left_inv := by
        intro b
        obtain ⟨c,rfl⟩ := lift b
        change matrix φ B (matrix φ A (φ ∘ c)) = φ ∘ c
        rw [reduce_matrix,reduce_matrix,ba]
      right_inv := by
        intro b
        obtain ⟨c,rfl⟩ := lift b
        change matrix φ A (matrix φ B (φ ∘ c)) = φ ∘ c
        rw [reduce_matrix,reduce_matrix,ab] }
  refine ⟨F,fun P Q h x => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨transform A c,(column_matrix hA c x) ▸ (h _).mp hc,(reduce_matrix φ A c).symm⟩
  rintro _ ⟨c,hc,rfl⟩
  refine ⟨_,⟨transform B c,?_,rfl⟩,?_⟩
  · apply (h _).mpr
    rwa [← column_matrix hB,E.apply_symm_apply]
  exact (reduce_matrix φ A _).trans (congrArg (φ ∘ ·) (ab c))

theorem score_invariant {E : (I → V) ≃ₗ[R] (I → V)} (he : Natural E)
    {P Q : Set (I → V)} (h : ∀ x, x ∈ P ↔ E x ∈ Q) (x : V) :
    score φ P x = score φ Q x := by
  obtain ⟨F,hF⟩ := residual_coordinates φ u l hu sur he
  unfold score
  rw [← hF _ _ h x]
  have hf := F.finrank_map_eq (Submodule.span k (directions φ P x))
  rw [Submodule.map_span] at hf
  exact hf.symm

#print axioms column_matrix
#print axioms residual_coordinates
#print axioms score_invariant

end Graviterra.Hat.Arithmetic.Extension
