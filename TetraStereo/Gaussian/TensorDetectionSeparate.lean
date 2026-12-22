import TetraStereo.Gaussian.TensorDetectionPower
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Graviterra — product witnesses and the finite reconstruction theorem

Each slot chooses its own vector and its own separating functional.
Their product factors through the algebraic tensor space. Surjecting
the slot set onto the alternatives allows any surplus slots and works
over every field, including every finite field.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} {J : Type z} [Fintype I] {C : Submodule K V}

def product (f : I → V →ₗ[K] K) : Tensor K V I →ₗ[K] K :=
  lift ((MultilinearMap.mkPiAlgebra K I K).compLinearMap f)

theorem product_word (f : I → V →ₗ[K] K) (x : I → V) :
    product f (word K x) = ∏ i, f i (x i) := lift_word _ x

omit [Fintype I] in
theorem separate {A : Submodule K V} (h : ¬ C ≤ A) :
    ∃ x ∈ C, ∃ f : V →ₗ[K] K, A ≤ LinearMap.ker f ∧ f x = 1 := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (show ¬ (C : Set V) ⊆ A from h)
  obtain ⟨f,hf,e⟩ := (0 : A →ₗ[K] K).exists_extend_of_notMem hn 1
  exact ⟨x,hx,f,fun y hy => LinearMap.congr_fun hf ⟨y,hy⟩,e⟩

theorem witness (A : I → Submodule K V) (h : ∀ i, ¬ C ≤ A i) :
    ∃ x : I → V, (∀ i, x i ∈ C) ∧ ∃ f : I → V →ₗ[K] K,
      (⨆ i, power I (A i)) ≤ LinearMap.ker (product f) ∧ product f (word K x) = 1 := by
  choose x hx f hf e using fun i => separate (h i)
  refine ⟨x,hx,f,iSup_le ?_,?_⟩
  · intro i
    apply power_le.mpr
    intro y hy
    rw [LinearMap.mem_ker,product_word]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i (hy i))
  rw [product_word]
  exact Finset.prod_eq_one (fun i _ => e i)

theorem reconstruction (A : I → Submodule K V) :
    power I C ≤ ⨆ i, power I (A i) ↔ ∃ i, C ≤ A i := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨x,hx,f,hf,e⟩ := witness A bad
    exact one_ne_zero (e.symm.trans (hf (h (word_mem hx))))
  rintro ⟨i,hi⟩
  exact (power_mono I hi).trans (le_iSup (fun i => power I (A i)) i)

omit [Fintype I] in
theorem record_range (I : Type w) (A : J → Submodule K V) :
    record I (range A) = ⨆ j, power I (A j) := by
  refine le_antisymm (record_le.mpr ?_) (iSup_le fun j => member I (mem_range_self j))
  rintro _ ⟨j,rfl⟩
  exact le_iSup (fun j => power I (A j)) j

theorem detect_cover {S : Set (Submodule K V)} (A : I → Submodule K V)
    (cover : range A = S) : power I C ≤ record I S ↔ ∃ a ∈ S, C ≤ a := by
  rw [← cover,record_range,reconstruction]
  exact ⟨fun ⟨i,h⟩ => ⟨_,mem_range_self i,h⟩,fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩⟩

theorem slots {α : Type z} {S : Set α} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ Fintype.card I) : ∃ A : I → α, range A = S := by
  letI := h.fintype
  letI : Nonempty S := ne.to_subtype
  have le : Fintype.card S ≤ Fintype.card I := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨fun i => (invFun e i).val,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (invFun e i).property
  intro x hx
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (leftInverse_invFun e.injective ⟨x,hx⟩)⟩

theorem detect {S : Set (Submodule K V)} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ Fintype.card I) :
    power I C ≤ record I S ↔ ∃ a ∈ S, C ≤ a := by
  obtain ⟨A,e⟩ := slots h ne n
  exact detect_cover A e

theorem at_degree {m : ℕ} {S : Set (Submodule K V)} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ m) :
    power (Fin m) C ≤ record (Fin m) S ↔ ∃ a ∈ S, C ≤ a :=
  detect h ne (by rwa [Fintype.card_fin])

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.witness
#print axioms Graviterra.TensorDetection.reconstruction
#print axioms Graviterra.TensorDetection.detect
#print axioms Graviterra.TensorDetection.at_degree
