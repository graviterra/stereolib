import TetraStereo.Gaussian.ScalarCopiesThree
import TetraStereo.Gaussian.ScalarMixTwelve

/-!
# Graviterra — the same vector orbit and integer law with different rates

Every shared Gaussian predicate is fixed setwise at every arity. A
fractional column test nevertheless separates the expansions, as does
the rank of the space of fixed vectors.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Twelve

open Function Set Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

theorem same_support : Set.range (colour a₁ b₁) = Set.range (colour a₂ b₂) := by
  have a : ∀ i, ∃ j, colour a₁ b₁ i = colour a₂ b₂ j := by decide
  have b : ∀ j, ∃ i, colour a₂ b₂ j = colour a₁ b₁ i := by decide
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact (a i).imp fun _ e => e.symm
  rintro _ ⟨j,rfl⟩
  exact (b j).imp fun _ e => e.symm

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "D" => shared 11 u hu
local notation "X₁" => tripleAction u hu a₁ b₁
local notation "X₂" => tripleAction u hu a₂ b₂
local notation "T" => ranked (model (Copies 11) u hu)

section
variable [Module ℚ (V (Copies 11) u hu)]

theorem same_orbit : Similar X₁ X₂ :=
  triple_similar 11 u hu apart₁ apart₂ same_support

theorem scores_differ : ¬ Agrees T D X₁ X₂ := by
  intro h
  have e := h ((D).full (I := Unit)) id id id
  rw [unit_probe 11 u hu a₁ b₁ apart₁,unit_probe 11 u hu a₂ b₂ apart₂,a₁_value,a₂_value] at e
  norm_num at e

def law (s t : Finset (Copies 11)) :=
  distribution (raw 11 u hu).inside (raw 11 u hu).closed (raw 11 u hu).linear
    (triple_graph u hu s t) (triple_keep 11 u hu s t)

theorem same_law : law u hu a₁ b₁ = law u hu a₂ b₂ := by
  apply DegreeLaw.injective
  let h := raw 11 u hu
  exact (representation h.inside h.closed h.linear (triple_graph u hu a₁ b₁)
    (triple_keep 11 u hu a₁ b₁)).trans ((identical u hu).trans
    (representation h.inside h.closed h.linear (triple_graph u hu a₂ b₂)
      (triple_keep 11 u hu a₂ b₂)).symm)

end

theorem collision :
    letI := scalars (Copies 11) u hu
    Bijective X₁ ∧ Bijective X₂ ∧ Preserves D X₁ ∧ Preserves D X₂ ∧
      Similar X₁ X₂ ∧ potential D X₁ = potential D X₂ ∧ law u hu a₁ b₁ = law u hu a₂ b₂ ∧
      (rate D X₁ = 5/12 ∧ rate D X₂ = 1/2) ∧ (Fractional D X₁ 1 (1/5) ∧ ¬ Fractional D X₂ 1 (1/5)) ∧
      ¬ Agrees T D X₁ X₂ := by
  letI := scalars (Copies 11) u hu
  exact ⟨triple_bijective _ _ _ _,triple_bijective _ _ _ _,triple_keep _ _ _ _ _,
    triple_keep _ _ _ _ _,same_orbit _ _,identical _ _,same_law _ _,rates _ _,separate _ _,scores_differ _ _⟩

#print axioms same_support
#print axioms same_orbit
#print axioms scores_differ
#print axioms same_law
#print axioms collision

end Graviterra.Gaussian.Cycle.Twelve
end
