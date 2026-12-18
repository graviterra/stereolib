import TetraStereo.Combinatorics.UniversalMolResonanceSingletWitness
import TetraStereo.Combinatorics.UniversalMolResonanceExchangeVariance

/-!
# Gram and shifted Hamiltonian forms on the five singlet witnesses

All 25 entries of each table come from integer contractions on the 64
spin configurations. The real matrix element below uses the shift of
Eq. (24) in arXiv:2011.12266v1 and allows an arbitrary longitudinal field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.SingletGram
open SingletWitness

/-- Overlap matrix of the unnormalized vectors. -/
def overlap : Fin 5 → Fin 5 → ℤ :=
  ![![8,6,0,0,-24], ![6,12,6,0,-18], ![0,6,12,0,0],
    ![0,0,0,12,0], ![-24,-18,0,0,108]]

/-- Pairing against the fixed residual directions, including the factor 1/4. -/
def pairing : Fin 5 → Fin 5 → ℤ :=
  ![![4,0,0,0,0], ![0,-12,-6,0,0], ![0,-6,-12,0,0],
    ![0,0,0,-12,0], ![0,0,0,0,36]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem gram24 : ∀ i j, ip (mode24 i) (mode24 j) = overlap i j := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem pairing24 : ∀ i j, ip (mode24 i) (image j) = 4 * pairing i j := by
  decide +kernel

/-- Matrix element of H − E times identity for any trial energy E. -/
theorem shifted (x y z B E : ℝ) (i j : Fin 5) :
    (∑ s, (mode24 i s : ℝ) *
      (actionR x y z B (fun u => (mode24 j u : ℝ)) s - E * mode24 j s)) =
      (-3*y/2 - z/2 - E) * overlap i j + (x * a j + y * b j + z * c j) * pairing i j := by
  have step (s : Config) : (mode24 i s : ℝ) *
      (actionR x y z B (fun u => (mode24 j u : ℝ)) s - E * mode24 j s) =
      (-3*y/2 - z/2 - E) * ((mode24 i s : ℝ) * mode24 j s) +
      (x * a j + y * b j + z * c j) / 4 * ((mode24 i s : ℝ) * image j s) := by
    rw [residual24]
    ring
  simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,ip_cast,gram24,pairing24]
  push_cast
  ring

assert_kernel_only gram24
assert_kernel_only pairing24
assert_kernel_only shifted

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.SingletGram
