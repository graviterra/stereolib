import TetraStereo.Gaussian.ShearDense
import TetraStereo.Gaussian.ShearContinuity

/-!
# Graviterra — removing depth dependence from the test on the actual quotient

A varying sequence of signed score cuts coincides exactly with a fixed test
on the limit space. Each frame has its own test. No consistency of the tests
in depth is required.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

theorem hat_eq_of_separation {S : System} {K : Type} [Fintype K] {P Q : Label S K}
    (h : separation P Q ≤ 0) : hat P = hat Q := by
  have h₁ : dim (P ⊓ Q) ≤ dim P := dim_mono inf_le_left
  have h₂ : dim (P ⊓ Q) ≤ dim Q := dim_mono inf_le_right
  unfold separation at h
  apply Set.Subset.antisymm
  · apply hat_le_of_dim
    linarith only [h₁,h₂,h]
  apply hat_le_of_dim
  rw [inf_comm]
  linarith only [h₁,h₂,h]

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

theorem frozen (p : Tests I) : ∃ a : I → Test, ∀ (B : Frames I) (J : Type) [Fintype J],
    hat (testLabel B p J u hu) = hat (weightedLabel B J u hu a) := by
  choose a ha using fun i => Test.freeze u hu (fun n => p n i)
  refine ⟨a,fun B J _ => Eq.symm (hat_eq_of_separation ?_)⟩
  apply le_of_forall_pos_le_add
  intro ε he
  let c := 2 * (Fintype.card J : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hδ : 0 < ε / (c+1) := by positivity
  have h := test_separation B (fun _ => a) p J u hu (r := ε/(c+1))
    (eventually_all.mpr fun i => ha i _ hδ)
  refine h.trans ?_
  change c * (ε/(c+1)) ≤ 0 + ε
  rw [zero_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he]

#print axioms hat_eq_of_separation
#print axioms frozen

end Graviterra.Shear
end
