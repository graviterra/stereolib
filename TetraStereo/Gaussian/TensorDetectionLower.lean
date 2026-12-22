import TetraStereo.Gaussian.TensorDetectionMoment

/-!
# Graviterra — lower moments and minimal finite supports

Equality at one order implies equality below it. Distinct measures
agreeing at order n cannot have a full set of size n. At the first
possible size n+1, every member of such a set has positive mass.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory Filter
universe v
variable {I : Type v} [Fintype I] {μ ν : Measure (Projection I)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s : Finset (Projection I)} {m n : ℕ}

theorem lower (eq : moment μ n = moment ν n) (le : m ≤ n) :
    moment μ m = moment ν m := by
  apply Matrix.ext
  intro a b
  have h := (read_entries eq).down agreement_one (expansion I) le (fun j => (a j,b j))
  have e := h.2.2
  simp only [Finset.prod_apply] at e
  exact e

theorem large_support (ne : μ ≠ ν) (eq : moment μ n = moment ν n)
    (hs : ∀ᵐ x ∂μ, x ∈ s) : n+1 ≤ s.card :=
  Nat.lt_of_not_ge fun le => ne (recover hs le eq)

theorem full_mass (ne : μ ≠ ν) (eq : moment μ n = moment ν n)
    (hs : ∀ᵐ x ∂μ, x ∈ s) (size : s.card = n+1) :
    ∀ x ∈ s, 0 < μ.real {x} := by
  classical
  intro x hx
  by_contra! zero
  have z : μ {x} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm zero measureReal_nonneg)
  have a : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]
    simpa using z
  have k : ∀ᵐ y ∂μ, y ∈ s.erase x := (a.and hs).mono fun _ h => Finset.mem_erase.mpr h
  exact (Finset.card_erase_lt_of_mem hx).not_ge (size.symm ▸ large_support ne eq k)

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.lower
#print axioms Graviterra.TensorDetection.Law.Projection.large_support
#print axioms Graviterra.TensorDetection.Law.Projection.full_mass
