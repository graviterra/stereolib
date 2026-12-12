import TetraStereo.Combinatorics.CommonRealization

/-! # Recovering a locally restricted global stereo relation

The background relation may impose arbitrary constraints on admissible
realizations. Each further restriction refers to one observed site value.
The sites can have different types, can overlap, and need not identify a pose.
-/

namespace TetraStereo.Combinatorics.RelativeStereoDomains

open Set

variable {X I : Type*} {V : I → Type*}

/-- Impose one allowed domain per observation on the same realization. -/
def restrict (R : Set X) (site : (i : I) → X → V i) (domain : (i : I) → Set (V i)) :
    Set X := {x | x ∈ R ∧ ∀ i, site i x ∈ domain i}

/-- The values at a site that actually have a common feasible realization. -/
def supported (site : (i : I) → X → V i) (A : Set X) (i : I) : Set (V i) :=
  site i '' A

/-- Replacing each input domain by its supported values preserves the whole
feasible set, even for empty domains or an empty site family. -/
theorem recover_from_supported (R : Set X) (site : (i : I) → X → V i)
    (domain : (i : I) → Set (V i)) :
    restrict R site (supported site (restrict R site domain)) = restrict R site domain := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    obtain ⟨y, hy, he⟩ := h i
    exact he ▸ hy.2 i
  · intro hx
    exact ⟨hx.1, fun i => ⟨x, hx, rfl⟩⟩

/-- Exact criterion for whether local domains, together with a fixed
background relation, can represent a record. -/
theorem representable_iff (R A : Set X) (site : (i : I) → X → V i) :
    (∃ domain, A = restrict R site domain) ↔
      A = restrict R site (supported site A) := by
  constructor
  · rintro ⟨domain, rfl⟩
    exact (recover_from_supported R site domain).symm
  · intro h
    exact ⟨supported site A, h⟩

/-- Two locally restricted records can be interchanged in every subsequent
test if their supported values agree site by site. -/
theorem restrict_eq_of_supported_eq (R : Set X) (site : (i : I) → X → V i)
    (D E : (i : I) → Set (V i))
    (h : ∀ i, supported site (restrict R site D) i = supported site (restrict R site E) i) :
    restrict R site D = restrict R site E := by
  calc
    _ = restrict R site (supported site (restrict R site D)) := (recover_from_supported ..).symm
    _ = restrict R site (supported site (restrict R site E)) := congrArg (restrict R site) (funext h)
    _ = _ := recover_from_supported ..

assert_kernel_only TetraStereo.Combinatorics.RelativeStereoDomains.recover_from_supported
assert_kernel_only TetraStereo.Combinatorics.RelativeStereoDomains.representable_iff
assert_kernel_only TetraStereo.Combinatorics.RelativeStereoDomains.restrict_eq_of_supported_eq

end TetraStereo.Combinatorics.RelativeStereoDomains
