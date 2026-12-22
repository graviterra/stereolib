import TetraStereo.Gaussian.TensorDetectionProducts
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Graviterra — finite support certificates and interpolation

A nonnegative test vanishing at exactly one parameter exposes that
parameter. Products test containment of the support in a finite set.
Deleting one factor at a time interpolates arbitrary values there.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
universe u
variable {Ω : Type u} {D : Ω → Ω → ℝ} {P : Submodule ℝ (Ω → ℝ)}

structure Exposes (D : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ a x, 0 ≤ D a x
  vanishes : ∀ a x, D a x = 0 ↔ x = a

namespace Exposes
variable (h : Exposes D)
include h

theorem positive (s : Finset Ω) : 0 ≤ (∏ a ∈ s, D a) := by
  intro x
  rw [Finset.prod_apply]
  exact Finset.prod_nonneg (fun a _ => h.nonneg a x)

theorem support (s : Finset Ω) (x : Ω) : (∏ a ∈ s, D a) x = 0 ↔ x ∈ s := by
  rw [Finset.prod_apply,Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨a,ha,e⟩ => (h.vanishes a x).mp e ▸ ha,
    fun hx => ⟨x,hx,(h.vanishes x x).mpr rfl⟩⟩

theorem interpolate (s : Finset Ω) (obs : ∀ t ⊆ s, (∏ a ∈ t, D a) ∈ P)
    (g : Ω → ℝ) : ∃ f ∈ P, ∀ x ∈ s, f x = g x := by
  classical
  let L := fun x => ∏ a ∈ s.erase x, D a
  let c := fun x => g x / L x x
  refine ⟨∑ x ∈ s, c x • L x,
    P.sum_mem (fun x _ => P.smul_mem (c x) (obs _ (Finset.erase_subset x s))),?_⟩
  intro x hx
  have ne : L x x ≠ 0 := fun e => Finset.notMem_erase x s ((h.support _ x).mp e)
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x hx]
  · exact div_mul_cancel₀ (g x) ne
  intro a _ ha
  have z : L a x = 0 := (h.support _ x).mpr (Finset.mem_erase.mpr ⟨Ne.symm ha,hx⟩)
  rw [Pi.smul_apply,z,smul_zero]

end Exposes
end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.Exposes.support
#print axioms Graviterra.TensorDetection.Law.Exposes.interpolate
