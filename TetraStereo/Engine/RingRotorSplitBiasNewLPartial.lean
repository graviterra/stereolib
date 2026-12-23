import TetraStereo.Engine.RingRotorSplitBiasNewLWords

/-! # Truncated moments of the first exit law for all terminal tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def partialMoment (N : ℕ) (g : ℕ → ℝ) (i k n : ℕ) :=
  ∑ z ∈ Finset.range n, (z:ℝ)^k*mass N g i z

theorem boundary (hi : i = 0 ∨ i = N) (g : ℕ → ℝ) (k n : ℕ) :
    partialMoment N g i k (n+1) = (0:ℝ)^k*g i := by
  simp [partialMoment,Finset.sum_range_succ',stopped hi,initial,hi]

theorem restart (hi : i+2 ≤ N) (g : ℕ → ℝ) (k n : ℕ) :
    2*partialMoment N g (i+1) k (n+1) =
      ∑ z ∈ Finset.range n, ((z:ℝ)+1)^k*(mass N g (i+2) z + mass N g i z) := by
  have h₀ : ¬(i+1=0 ∨ i+1=N) := by omega
  rw [partialMoment,Finset.sum_range_succ',initial,if_neg h₀,mul_zero,add_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [first_step g hi]
  push_cast
  ring

theorem rec_zero (hi : i+2 ≤ N) (g : ℕ → ℝ) (n : ℕ) :
    2*partialMoment N g (i+1) 0 (n+1) =
      partialMoment N g (i+2) 0 n + partialMoment N g i 0 n := by
  rw [restart hi]
  simp only [partialMoment,pow_zero,one_mul,Finset.sum_add_distrib]

theorem rec_one (hi : i+2 ≤ N) (g : ℕ → ℝ) (n : ℕ) :
    2*partialMoment N g (i+1) 1 (n+1) =
      partialMoment N g (i+2) 1 n + partialMoment N g i 1 n +
      2*partialMoment N g (i+1) 0 (n+1) := by
  rw [restart hi,restart hi]
  simp only [partialMoment,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem rec_two (hi : i+2 ≤ N) (g : ℕ → ℝ) (n : ℕ) :
    2*partialMoment N g (i+1) 2 (n+1) =
      partialMoment N g (i+2) 2 n + partialMoment N g i 2 n +
      2*(partialMoment N g (i+2) 1 n + partialMoment N g i 1 n) +
      2*partialMoment N g (i+1) 0 (n+1) := by
  rw [restart hi,restart hi]
  simp only [partialMoment,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  ring

assert_kernel_only rec_zero
assert_kernel_only rec_one
assert_kernel_only rec_two
end TetraStereo.Engine.RingSaddle.Lattice.Walk
