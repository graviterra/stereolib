import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Group.Commute.Units

/-!
# Graviterra — tensor faithfulness and the intersection of the two actions

We avoid localization. In the tensor domain every nonzero element divides
a nonzero element of the polynomial subalgebra over the ordinary field.
Commuting factors of a unit are units even in a noncommutative target.
This proves the assertion directly for the two copies, or for an arbitrary
second field with a transcendence basis. The tensor domain and polynomial
unit hypotheses are explicit.
-/

noncomputable section
namespace Graviterra.UnitsTensor

open scoped TensorProduct
open Algebra

variable {k K E A ι : Type*} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Ring A]

/-- This step works for a domain algebraic over any subdomain. -/
theorem unit_of_algebraic {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [NoZeroDivisors T] (F : T →+* A)
    (h : ∀ r : R, r ≠ 0 → IsUnit (F (algebraMap R T r)))
    {x : T} (hx : x ≠ 0) (ha : IsAlgebraic R x) : IsUnit (F x) := by
  obtain ⟨r, hr, y, e⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  have hu := h r hr
  rw [e, map_mul] at hu
  exact (((Commute.all x y).map F).isUnit_mul_iff.mp hu).1

/-- Move the algebraicity of the right factor from k to the ring generated
by its basis images over K, then use tensor induction. -/
theorem tensor_algebraic [IsDomain (K ⊗[k] E)] {v : ι → E}
    (hv : IsTranscendenceBasis k v) (z : K ⊗[k] E) :
    IsAlgebraic (adjoin K (Set.range (fun i => (1 : K) ⊗ₜ[k] v i))) z := by
  let B := adjoin k (Set.range v)
  let D := adjoin K (Set.range (fun i => (1 : K) ⊗ₜ[k] v i))
  let j : E →ₐ[k] K ⊗[k] E := Algebra.TensorProduct.includeRight
  have mem : ∀ x : E, x ∈ B → j x ∈ D := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact subset_adjoin ⟨i, rfl⟩
    | algebraMap c =>
      rw [j.commutes, IsScalarTower.algebraMap_apply k K (K ⊗[k] E)]
      exact D.algebraMap_mem _
    | add x y _ _ h₁ h₂ => rw [map_add]; exact D.add_mem h₁ h₂
    | mul x y _ _ h₁ h₂ => rw [map_mul]; exact D.mul_mem h₁ h₂
  let m : B →+* D := (j.toRingHom.comp B.val.toRingHom).codRestrict D
    (fun x => mem x.val x.property)
  have inj : Function.Injective m :=
    fun _ _ h => Subtype.ext (j.injective (congrArg Subtype.val h))
  change IsAlgebraic D z
  induction z using TensorProduct.induction_on with
  | zero => exact isAlgebraic_zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | tmul x y =>
    have hy : IsAlgebraic B y := hv.isAlgebraic.1 y
    have hright : IsAlgebraic D (j y) :=
      hy.ringHom_of_comp_eq m j inj rfl
    have hleft : IsAlgebraic D (x ⊗ₜ[k] (1 : E)) :=
      isAlgebraic_algebraMap (A := K ⊗[k] E) (⟨_, D.algebraMap_mem x⟩ : D)
    simpa only [j, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hleft.mul hright

variable [Algebra k A] [Algebra K A] [IsScalarTower k K A]

/-- K acts centrally in the arithmetic table. The second field is only
required to act by k-algebra homomorphisms. -/
def product (K : Type*) [Field K] [Algebra k K] [Algebra K A] [IsScalarTower k K A]
    (g : E →ₐ[k] A) : (K ⊗[k] E) →ₐ[K] A :=
  Algebra.TensorProduct.lift (Algebra.ofId K A) g (fun x y => Algebra.commutes x (g y))

theorem product_tmul (g : E →ₐ[k] A) (x : K) (y : E) :
    product K g (x ⊗ₜ[k] y) = algebraMap K A x * g y :=
  rfl

variable {v : ι → E} (g : E →ₐ[k] A) (p : MvPolynomial ι K →ₐ[K] A)

/-- Only the values on variables must be compared to the prescribed action. -/
theorem on_polynomials (hmatch : ∀ i, g (v i) = p (MvPolynomial.X i)) :
    (product K g).comp (MvPolynomial.aeval (fun i => (1 : K) ⊗ₜ[k] v i)) = p := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, product_tmul, map_one, one_mul, hmatch]

theorem tensor_units [IsDomain (K ⊗[k] E)] (hv : IsTranscendenceBasis k v)
    (hmatch : ∀ i, g (v i) = p (MvPolynomial.X i))
    (hp : ∀ q, q ≠ 0 → IsUnit (p q))
    {z : K ⊗[k] E} (hz : z ≠ 0) : IsUnit (product K g z) := by
  refine unit_of_algebraic (product K g).toRingHom ?_ hz (tensor_algebraic hv z)
  rintro ⟨x, hx⟩ hn
  change IsUnit (product K g x)
  have hne : x ≠ 0 := fun h => hn (Subtype.ext h)
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  change IsUnit (((product K g).comp (MvPolynomial.aeval (fun i => (1 : K) ⊗ₜ[k] v i))) q)
  rw [on_polynomials g p hmatch]
  exact hp q (fun h => hne (by rw [h, map_zero]))

theorem tensor_injective [IsDomain (K ⊗[k] E)] [Nontrivial A]
    (hv : IsTranscendenceBasis k v)
    (hmatch : ∀ i, g (v i) = p (MvPolynomial.X i))
    (hp : ∀ q, q ≠ 0 → IsUnit (p q)) :
    Function.Injective (product K g) := by
  intro x y e
  by_contra h
  exact (tensor_units g p hv hmatch hp (sub_ne_zero.mpr h)).ne_zero
    (by rw [map_sub, e, sub_self])

/-- Contract the second tensor factor by a linear functional taking 1 to 1. -/
theorem intersection (inj : Function.Injective (product K g)) :
    Set.range (algebraMap K A) ∩ Set.range g = Set.range (algebraMap k A) := by
  ext a
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have e : x ⊗ₜ[k] (1 : E) = (1 : K) ⊗ₜ[k] y := by
      apply inj
      simp [product_tmul, hy]
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : E) ≠ 0)
    have ex := congrArg (fun z => TensorProduct.rid k K (ℓ.lTensor K z)) e
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hℓ, map_one, one_mul,
      Algebra.smul_def, mul_one] at ex
    exact ⟨ℓ y, by rw [IsScalarTower.algebraMap_apply k K A, ← ex]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨algebraMap k K x, (IsScalarTower.algebraMap_apply k K A x).symm⟩,
      ⟨algebraMap k E x, g.commutes x⟩⟩

#print axioms unit_of_algebraic
#print axioms tensor_algebraic
#print axioms on_polynomials
#print axioms tensor_units
#print axioms tensor_injective
#print axioms intersection

end Graviterra.UnitsTensor
end
