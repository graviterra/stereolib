import TetraStereo.Combinatorics.UniversalMolResonancePhaseBasis
import TetraStereo.Combinatorics.UniversalMolResonancePhaseData

/-!
# Orthogonality and completeness of the six-spin basis

Columns with different magnetizations have disjoint supports. Within each
magnetization sector, check their inner products over the integers and
pass the result to the real synthesis map.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

noncomputable def vec (i : Idx) (s : Config) : ℝ := col i s

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

private theorem support_mag :
    ∀ i s, col i s ≠ 0 → twiceMz s = 2 * mag i.1 := by decide +kernel

private theorem positive_norm : ∀ i, 0 < ip (col i) (col i) := by decide +kernel

private def Within (b : Block) : Prop :=
  ∀ (m : Magnetic b) (k : Fin (dim b)) (j : Idx),
    mag ⟨b,m⟩ = mag j.1 → (⟨⟨b,m⟩,k⟩ : Idx) ≠ j → ip (col ⟨⟨b,m⟩,k⟩) (col j) = 0

private instance (b : Block) : Decidable (Within b) := by
  unfold Within
  infer_instance

private theorem within0 : Within 0 := by decide +kernel
private theorem within1 : Within 1 := by decide +kernel
private theorem within2 : Within 2 := by decide +kernel
private theorem within3 : Within 3 := by decide +kernel
private theorem within4 : Within 4 := by decide +kernel
private theorem within5 : Within 5 := by decide +kernel
private theorem within6 : Within 6 := by decide +kernel
private theorem within7 : Within 7 := by decide +kernel
private theorem within8 : Within 8 := by decide +kernel
private theorem within9 : Within 9 := by decide +kernel
private theorem within10 : Within 10 := by decide +kernel
private theorem within11 : Within 11 := by decide +kernel
private theorem within12 : Within 12 := by decide +kernel
private theorem within13 : Within 13 := by decide +kernel

private theorem within (b : Block) : Within b := by
  fin_cases b
  · exact within0
  · exact within1
  · exact within2
  · exact within3
  · exact within4
  · exact within5
  · exact within6
  · exact within7
  · exact within8
  · exact within9
  · exact within10
  · exact within11
  · exact within12
  · exact within13

theorem orthogonal (i j : Idx) (ne : i ≠ j) : ip (col i) (col j) = 0 := by
  by_cases hm : mag i.1 = mag j.1
  · exact within i.1.1 i.1.2 i.2 j hm ne
  apply Finset.sum_eq_zero
  intro s _
  by_cases a : col i s = 0
  · exact mul_eq_zero_of_left a _
  by_cases b : col j s = 0
  · exact mul_eq_zero_of_right _ b
  have ha := support_mag i s a
  have hb := support_mag j s b
  omega

theorem basis : Function.Bijective (synth vec) := by
  apply synth_bijective vec count
  · intro i j ne
    rw [show (∑ s, vec i s * vec j s) = (ip (col i) (col j) : ℝ) from ip_cast _ _,
      orthogonal i j ne, Int.cast_zero]
  · intro i
    rw [show (∑ s, vec i s * vec i s) = (ip (col i) (col i) : ℝ) from ip_cast _ _]
    exact_mod_cast positive_norm i

assert_kernel_only orthogonal
assert_kernel_only basis

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
