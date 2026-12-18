import TetraStereo.Combinatorics.FourLawWConvex

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable [Fact p.Prime] {v : Word p}

theorem classification (K : Projector v) (L : Projector (flip v)) :
    (AllReplicated v ∧ AllReplicated (flip v)) ↔ Antitone (joint K L) := by
  rw [← empty_iff]
  refine ⟨joint_declines K L,fun h => ?_⟩
  rw [← not_nonempty_iff_eq_empty,decoder_iff K L]
  exact fun ⟨j,hi⟩ => hi.not_ge (h (Nat.zero_le j))

theorem dichotomy (K : Projector v) (L : Projector (flip v)) :
    (Antitone (joint K L) ∧ execute (parityCounts 6 v) = ∅) ∨
    ((execute (parityCounts 6 v)).Nonempty ∧
     (∀ R : ℝ, ∃ j, R < joint K L j) ∧
     (∃ i, ∀ j ≥ i, joint K L j < joint K L (j+1)) ∧
     ∀ w, parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w) := by
  by_cases h : execute (parityCounts 6 v) = ∅
  · exact Or.inl ⟨joint_declines K L h,h⟩
  have ne := nonempty_iff_ne_empty.mpr h
  refine Or.inr ⟨ne,grows K L ((precise v).mp ne),?_,identified v ne⟩
  by_contra! fail
  have down : Antitone (joint K L) := by
    apply antitone_nat_of_succ_le
    intro i
    by_contra! hi
    obtain ⟨j,le,low⟩ := fail i
    exact low.not_gt (rising_forever K L hi j le)
  exact h ((empty_iff v).mpr ((classification K L).mpr down))

/-- A single strict growth step per word suffices. The global
existence of such a step remains a hypothesis. -/
theorem sufficient (h : ∀ v : Word p, ∃ (K : Projector v) (L : Projector (flip v))
    (i : ℕ), joint K L i < joint K L (i+1)) : orderAt p ≤ 6 := by
  apply full_implies_six
  intro v
  obtain ⟨K,L,i,up⟩ := h v
  apply (precise v).mp
  exact nonempty_iff_ne_empty.mpr (fun no => up.not_ge (joint_declines K L no (Nat.le_succ i)))

assert_kernel_only one_step
assert_kernel_only fixed_seed
assert_kernel_only total_iff
assert_kernel_only dual_iff
assert_kernel_only stronger_test
assert_kernel_only inclusive
assert_kernel_only uncertainty_product
assert_kernel_only empty_iff
assert_kernel_only log_convex
assert_kernel_only classification
assert_kernel_only dichotomy
assert_kernel_only sufficient
#print axioms classification
#print axioms dichotomy
#print axioms sufficient

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
