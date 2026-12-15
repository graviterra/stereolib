import TetraStereo.Combinatorics.UniversalNoiseHamming
import TetraStereo.Combinatorics.UniversalNoiseHexFast
import TetraStereo.Combinatorics.UniversalNoiseInverseLimit
import TetraStereo.Combinatorics.UniversalNoiseInverseMinimax
import TetraStereo.Combinatorics.UniversalNoiseInverseMeter
import TetraStereo.Combinatorics.UniversalNoiseRingCut
import TetraStereo.Combinatorics.UniversalNoiseScaleFaults
import TetraStereo.Combinatorics.UniversalNoiseStereo
import TetraStereo.Combinatorics.UniversalNoiseWalsh

/-! # Common spatial witnesses, inverse six-ring geometry and noisy cuts

The spatial hypotheses are the explicit mixed constraints. The analytic
inverse assumes a scaled equiangular and equilateral six-cycle with q > 1.
The cut results concern the stated labelled readings and shared budgets.
See docs/papers/ring-motion-manuscript/universal-noise.md.
-/
namespace TetraStereo.Combinatorics.Universal.Noise
open ContactWalsh
open scoped symmDiff Classical
noncomputable section

/-- The matrix and communication statements refer to the same relation. -/
theorem same_ball {I : Type} [Fintype I] [DecidableEq I] (t : ℕ) (x y : Cube I) :
    Walsh.translate (Walsh.ball t) x y = 1 ↔
      Walsh.mask I y ∈ Hamming.ball t (Walsh.mask I x) := by
  have eq : Walsh.mask I x ∆ Walsh.mask I y = Finset.univ.filter fun i => x i ≠ y i := by
    ext i
    have bit : ∀ u v : ZMod 2, ((u ≠ 0 ∧ ¬ v ≠ 0) ∨ (v ≠ 0 ∧ ¬ u ≠ 0)) ↔ u ≠ v := by decide
    simp only [Finset.mem_symmDiff,Walsh.mask,Equiv.coe_fn_mk,Finset.mem_filter,
      Finset.mem_univ,true_and,bit]
  rw [Walsh.ball_entry]
  change _ ↔ (Walsh.mask I x ∆ Walsh.mask I y).card ≤ t
  rw [eq]
  simp

theorem eight_five (M : Type) [Fintype M] :
    ((∃ (send : Finset (Fin 3) → M) (read : M → Finset (Fin 3) → Bool),
      Hamming.Correct 1 send read) ↔ 8 ≤ Fintype.card M) ∧
    (Walsh.translate (Walsh.ball (I:=Fin 3) 1)).rank = 5 := by
  refine ⟨?_,Walsh.rank_three⟩
  simpa using Hamming.message_iff (Fin 3) M 1

assert_kernel_only same_ball
assert_kernel_only eight_five
assert_kernel_only Stereo.batchM_spec
assert_kernel_only Stereo.ambiguous_pair_iff
assert_kernel_only Hex.feasible_iff
assert_kernel_only Hex.Inverse.image_positive
assert_kernel_only Hex.Inverse.singleton
assert_kernel_only Hex.Inverse.constant_iff
assert_kernel_only Hex.Inverse.congruent
assert_kernel_only Hex.Inverse.inverseM_spec
assert_kernel_only Hex.Inverse.continuous_selection
assert_kernel_only Hex.Inverse.stable_sharp
assert_kernel_only Hex.Inverse.minimax
assert_kernel_only Hex.Cycle.orientation
assert_kernel_only Hex.Cycle.unit_gap_iff
assert_kernel_only Hex.sharp
assert_kernel_only Hex.compiled_radius
assert_kernel_only Hex.scale_sharp
assert_kernel_only Hex.scale_faults_window_iff
assert_kernel_only Hex.Cut.exact
assert_kernel_only Layers.block_rank
assert_kernel_only Walsh.rank_ball_one
end
end TetraStereo.Combinatorics.Universal.Noise
