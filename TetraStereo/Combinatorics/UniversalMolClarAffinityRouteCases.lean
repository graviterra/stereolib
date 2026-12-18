import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteLastDouble

/-! # Exhaustion of the intermediate masks for all initial pairs -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

set_option maxHeartbeats 750000 in
theorem Aligned.impossible1 (e : Aligned s₁ B u) : False := by
  have forms : ∀ B : Mask, ({s₀,s₁} : Mask) ⊆ B →
      (∃ k, k ∈ B ∧ k ∉ ({s₀,s₁} : Mask)) →
      B = {s₀,s₁,s₂} ∨ B = {s₀,s₁,s₃} ∨ B = {s₀,s₁,s₄} ∨ B = {s₀,s₁,s₅} ∨
      (s₂ ∈ B ∧ s₃ ∈ B) ∨
      (s₂ ∈ B ∧ s₄ ∈ B) ∨
      (s₂ ∈ B ∧ s₅ ∈ B) ∨
      (s₃ ∈ B ∧ s₄ ∈ B) ∨
      (s₃ ∈ B ∧ s₅ ∈ B) ∨
      (s₄ ∈ B ∧ s₅ ∈ B) := by
    decide +kernel
  rcases forms B e.eqs.grow e.eqs.progress with
    rfl|rfl|rfl|rfl|h|h|h|h|h|h
  · exact e.last12
  · exact e.last13
  · exact e.last14
  · exact e.last15
  · exact e.exclude123 h.1 h.2
  · exact e.exclude124 h.1 h.2
  · exact e.exclude125 h.1 h.2
  · exact e.exclude134 h.1 h.2
  · exact e.exclude135 h.1 h.2
  exact e.exclude145 h.1 h.2

assert_kernel_only Aligned.impossible1

set_option maxHeartbeats 750000 in
theorem Aligned.impossible2 (e : Aligned s₂ B u) : False := by
  have forms : ∀ B : Mask, ({s₀,s₂} : Mask) ⊆ B →
      (∃ k, k ∈ B ∧ k ∉ ({s₀,s₂} : Mask)) →
      B = {s₀,s₂,s₁} ∨ B = {s₀,s₂,s₃} ∨ B = {s₀,s₂,s₄} ∨ B = {s₀,s₂,s₅} ∨ B = {s₀,s₂,s₁,s₄} ∨
      (s₁ ∈ B ∧ s₃ ∈ B) ∨
      (s₁ ∈ B ∧ s₅ ∈ B) ∨
      (s₃ ∈ B ∧ s₄ ∈ B) ∨
      (s₃ ∈ B ∧ s₅ ∈ B) ∨
      (s₄ ∈ B ∧ s₅ ∈ B) := by
    decide +kernel
  rcases forms B e.eqs.grow e.eqs.progress with
    rfl|rfl|rfl|rfl|rfl|h|h|h|h|h
  · exact e.last21
  · exact e.last23
  · exact e.last24
  · exact e.last25
  · exact e.last214
  · exact e.exclude213 h.1 h.2
  · exact e.exclude215 h.1 h.2
  · exact e.exclude234 h.1 h.2
  · exact e.exclude235 h.1 h.2
  exact e.exclude245 h.1 h.2

assert_kernel_only Aligned.impossible2

set_option maxHeartbeats 750000 in
theorem Aligned.impossible3 (e : Aligned s₃ B u) : False := by
  have forms : ∀ B : Mask, ({s₀,s₃} : Mask) ⊆ B →
      (∃ k, k ∈ B ∧ k ∉ ({s₀,s₃} : Mask)) →
      B = {s₀,s₃,s₁} ∨ B = {s₀,s₃,s₂} ∨ B = {s₀,s₃,s₄} ∨ B = {s₀,s₃,s₅} ∨
      (s₁ ∈ B ∧ s₂ ∈ B) ∨
      (s₁ ∈ B ∧ s₄ ∈ B) ∨
      (s₁ ∈ B ∧ s₅ ∈ B) ∨
      (s₂ ∈ B ∧ s₄ ∈ B) ∨
      (s₂ ∈ B ∧ s₅ ∈ B) ∨
      (s₄ ∈ B ∧ s₅ ∈ B) := by
    decide +kernel
  rcases forms B e.eqs.grow e.eqs.progress with
    rfl|rfl|rfl|rfl|h|h|h|h|h|h
  · exact e.last31
  · exact e.last32
  · exact e.last34
  · exact e.last35
  · exact e.exclude312 h.1 h.2
  · exact e.exclude314 h.1 h.2
  · exact e.exclude315 h.1 h.2
  · exact e.exclude324 h.1 h.2
  · exact e.exclude325 h.1 h.2
  exact e.exclude345 h.1 h.2

assert_kernel_only Aligned.impossible3

end
end TetraStereo.Clar.Affinity.Route
