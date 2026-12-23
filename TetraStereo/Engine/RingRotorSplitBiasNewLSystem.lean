import TetraStereo.Engine.RingRotorSplitBiasNewLBound

/-! # First-step equations on the actual fair-word exit moments -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

variable {g : ℕ → ℝ}

theorem converges (hg : ∀ j, g j ∈ Icc (0:ℝ) 1) (hi : i ≤ N) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (partialMoment N g i k) atTop (𝓝 (moment N g i k)) :=
  (summable_moment hg hi hk).hasSum.tendsto_sum_nat

theorem converges_next (hg : ∀ j, g j ∈ Icc (0:ℝ) 1) (hi : i ≤ N) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun n => 2 * partialMoment N g i k (n+1)) atTop (𝓝 (2*moment N g i k)) :=
  ((converges hg hi hk).comp (tendsto_add_atTop_nat 1)).const_mul _

theorem edge (hi : i = 0 ∨ i = N) (g : ℕ → ℝ) (k : ℕ) :
    moment N g i k = (0:ℝ)^k*g i := by
  unfold moment
  rw [tsum_eq_single 0]
  · rw [initial,if_pos hi,Nat.cast_zero]
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => rw [stopped hi,mul_zero]

theorem harmonic_mass (hg : ∀ j, g j ∈ Icc (0:ℝ) 1) (hi : i+2 ≤ N) :
    moment N g (i+2) 0 + moment N g i 0 = 2*moment N g (i+1) 0 := by
  refine tendsto_nhds_unique ?_ (converges_next hg (by omega : i+1 ≤ N) (by decide : 0 ≤ 2))
  simp_rw [rec_zero hi]
  exact (converges hg hi (by decide : 0 ≤ 2)).add (converges hg (by omega) (by decide))

theorem linear_mass (hg : ∀ j, g j ∈ Icc (0:ℝ) 1) (hi : i+2 ≤ N) :
    moment N g (i+2) 1 + moment N g i 1 + 2*moment N g (i+1) 0 =
      2*moment N g (i+1) 1 := by
  refine tendsto_nhds_unique ?_ (converges_next hg (by omega : i+1 ≤ N) (by decide : 1 ≤ 2))
  simp_rw [rec_one hi]
  exact ((converges hg hi (by decide : 1 ≤ 2)).add
    (converges hg (by omega) (by decide))).add (converges_next hg (by omega) (by decide))

theorem quadratic_mass (hg : ∀ j, g j ∈ Icc (0:ℝ) 1) (hi : i+2 ≤ N) :
    moment N g (i+2) 2 + moment N g i 2 +
      2*(moment N g (i+2) 1 + moment N g i 1) + 2*moment N g (i+1) 0 =
      2*moment N g (i+1) 2 := by
  refine tendsto_nhds_unique ?_ (converges_next hg (by omega : i+1 ≤ N) (k := 2) le_rfl)
  simp_rw [rec_two hi]
  have h (k : ℕ) (hk : k ≤ 2) := (converges hg hi hk).add
    (converges hg (by omega : i ≤ N) hk)
  exact ((h 2 le_rfl).add ((h 1 (by decide)).const_mul _)).add
    (converges_next hg (by omega) (by decide))

assert_kernel_only harmonic_mass
assert_kernel_only linear_mass
assert_kernel_only quadratic_mass
end TetraStereo.Engine.RingSaddle.Lattice.Walk
