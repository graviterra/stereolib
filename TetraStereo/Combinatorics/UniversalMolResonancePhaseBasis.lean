import TetraStereo.Combinatorics.UniversalMolResonanceSingletWitness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Completeness of orthogonal spin coordinates

Projection on each unnormalized column recovers its coefficient times
the squared length of that column. Equal finite dimensions then make
synthesis onto the full space of spin amplitudes.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

noncomputable section

def synth {I X : Type} [Fintype I] (v : I → X → ℝ) (c : I → ℝ) (s : X) : ℝ :=
  ∑ i, c i * v i s

theorem synth_bijective {I X : Type} [Fintype I] [Fintype X] (v : I → X → ℝ)
    (card : Fintype.card I = Fintype.card X)
    (orth : ∀ i j, i ≠ j → (∑ s, v i s * v j s) = 0)
    (pos : ∀ i, 0 < ∑ s, v i s * v i s) : Function.Bijective (synth v) := by
  classical
  have recover (c : I → ℝ) (j : I) :
      (∑ s, synth v c s * v j s) = c j * ∑ s, v j s * v j s := by
    simp only [synth, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_single j]
    · intro i _ ne
      rw [orth i j ne, mul_zero]
    · simp
  let L : (I → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := synth v
      map_add' := by
        intro c d
        funext s
        simp [synth, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro t c
        funext s
        simp [synth, mul_assoc, Finset.mul_sum] }
  have inj : Function.Injective (synth v) := by
    intro c d eq
    funext j
    apply mul_right_cancel₀ (pos j).ne'
    rw [← recover, ← recover, eq]
  have dim : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (X → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, card]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := L)).mp inj⟩

assert_kernel_only synth_bijective

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
