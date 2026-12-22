import TetraStereo.Gaussian.TensorDetectionSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Graviterra — tensor subspaces and one shared alternative

The power of a subspace is the span of the pure words with all slots
in that subspace. It is exactly the range of an injective linear map
from its own algebraic tensor space. Observations sum such powers.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} {W : Type z} [AddCommGroup W] [Module K W]

def tensorMap (I : Type w) (T : V →ₗ[K] W) : Tensor K V I →ₗ[K] Tensor K W I :=
  lift ((word K).compLinearMap (fun _ => T))

@[simp] theorem tensorMap_word (T : V →ₗ[K] W) (x : I → V) :
    tensorMap I T (word K x) = word K (T ∘ x) := lift_word _ x

theorem tensorMap_injective (I : Type w) {T : V →ₗ[K] W} (h : Injective T) :
    Injective (tensorMap I T) := by
  obtain ⟨U,hu⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have e : (tensorMap I U).comp (tensorMap I T) = LinearMap.id := by
    apply ext
    intro x
    rw [LinearMap.comp_apply,tensorMap_word,tensorMap_word,LinearMap.id_apply]
    exact congrArg (word K) (funext fun i => LinearMap.congr_fun hu (x i))
  exact LeftInverse.injective (g := tensorMap I U) (fun t => LinearMap.congr_fun e t)

def power (I : Type w) (A : Submodule K V) : Submodule K (Tensor K V I) :=
  Submodule.span K ((word K) '' {x : I → V | ∀ i, x i ∈ A})

def record (I : Type w) (S : Set (Submodule K V)) : Submodule K (Tensor K V I) :=
  ⨆ A ∈ S, power I A

variable {A B : Submodule K V} {P : Submodule K (Tensor K V I)}
  {S T : Set (Submodule K V)}

theorem word_mem {x : I → V} (h : ∀ i, x i ∈ A) : word K x ∈ power I A :=
  Submodule.subset_span ⟨x,h,rfl⟩

theorem power_le : power I A ≤ P ↔ ∀ x : I → V, (∀ i, x i ∈ A) → word K x ∈ P := by
  constructor
  · exact fun h _ hx => h (word_mem hx)
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem power_range (I : Type w) (A : Submodule K V) :
    power I A = LinearMap.range (tensorMap I A.subtype) := by
  refine le_antisymm (power_le.mpr ?_) ?_
  · intro x hx
    exact ⟨word K (fun i => (⟨x i,hx i⟩ : A)),tensorMap_word _ _⟩
  rintro _ ⟨t,rfl⟩
  induction t using induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x =>
    rw [map_smul,tensorMap_word]
    exact Submodule.smul_mem _ _ (word_mem (fun i => (x i).property))

theorem power_embedding (I : Type w) (A : Submodule K V) :
    Injective (tensorMap I A.subtype) ∧ power I A = LinearMap.range (tensorMap I A.subtype) :=
  ⟨tensorMap_injective I A.subtype_injective,power_range I A⟩

theorem power_mono (I : Type w) (h : A ≤ B) : power I A ≤ power I B :=
  power_le.mpr fun _ hx => word_mem fun i => h (hx i)

theorem power_top (I : Type w) : power I (⊤ : Submodule K V) = ⊤ := by
  refine top_unique ?_
  rw [← word_span K V I]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact word_mem (fun _ => Submodule.mem_top)

theorem power_bot (I : Type w) [Nonempty I] : power I (⊥ : Submodule K V) = ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact bot_unique (power_le.mpr fun _ hx => (word K).map_coord_zero i (hx i))

theorem record_le : record I S ≤ P ↔ ∀ A ∈ S, power I A ≤ P := by
  simp only [record,iSup_le_iff]

theorem member (I : Type w) (h : A ∈ S) : power I A ≤ record I S :=
  record_le.mp le_rfl A h

theorem empty_eq_zero (I : Type w) [Nonempty I] :
    record I (∅ : Set (Submodule K V)) = record I ({⊥} : Set (Submodule K V)) := by
  simp [record,power_bot]

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.power_embedding
#print axioms Graviterra.TensorDetection.power_top
#print axioms Graviterra.TensorDetection.record_le
#print axioms Graviterra.TensorDetection.empty_eq_zero
