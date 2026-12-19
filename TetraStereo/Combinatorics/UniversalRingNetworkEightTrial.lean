import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbedBall
import TetraStereo.Combinatorics.UniversalRingNetworkEightResidual

/-!
# Attainment in a crossing-free neighbourhood

Only the u-v lock is omitted. The same trial saturates the sharp
estimate at every sufficiently small nonzero parameter.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
noncomputable section

def trial (t : ℝ) : Site → V
  | u => Fork.trial t .u
  | v => Fork.trial t .v
  | i => base i

theorem trial_zero : trial 0 = base := by
  funext i
  cases i <;> simp only [trial,Fork.trial_zero] <;> rfl

theorem trial_velocity :
    HasDerivAt (fun t => trial t u) !₂[6,0,0] 0 ∧
    HasDerivAt (fun t => trial t v) !₂[0,6,0] 0 := by
  constructor
  · simpa [trial,Fork.rate] using Fork.trial_velocity .u
  simpa [trial,Fork.rate] using Fork.trial_velocity .v

theorem trial_locked (t : ℝ) : Locked released base (trial t) := by
  have nz : 1 + t^2 ≠ 0 := by positivity
  intro i j h
  cases i <;> cases j <;> try rfl
  all_goals try exact absurd h (by decide)
  all_goals
    norm_num [table,trial,Fork.trial,Fork.rate,Fork.base,base,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ,Matrix.cons_val_two]
    field_simp
    ring

theorem trial_residual (t : ℝ) : table (trial t) (u,v) - 9 = 72*t^4/(1+t^2)^2 := by
  have e := Fork.trial_residual t
  rw [Fork.base_sq] at e
  norm_num [Fork.sq] at e
  exact e

theorem trial_order_four :
    Tendsto (fun t => (table (trial t) (u,v) - 9)/t^4) (𝓝[≠] (0:ℝ)) (𝓝 72) := by
  have eq : table Fork.base (.u,.v) = 9 := by rw [Fork.base_sq]; norm_num [Fork.sq]
  rw [← eq]
  exact Fork.trial_order_four

theorem trial_equal (t : ℝ) :
    table (trial t) (u,a) + table (trial t) (u,b) - 2 = 72*t^2/(1+t^2) ∧
    table (trial t) (v,c) + table (trial t) (v,d) - 8 = 72*t^2/(1+t^2) := by
  have nz : 1 + t^2 ≠ 0 := by positivity
  constructor <;>
    norm_num [table,trial,Fork.trial,Fork.rate,Fork.base,base,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ,Matrix.cons_val_two] <;> field_simp <;> ring

theorem sharp_embedded :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Embedded (trial t) ∧ Locked released base (trial t) ∧
      0 < table (trial t) (u,v) - 9 ∧
      min (table (trial t) (u,a)+table (trial t) (u,b)-2)
        (table (trial t) (v,c)+table (trial t) (v,d)-8) ^ 2 =
        72 * (table (trial t) (u,v)-9) := by
  have ct : ContinuousAt trial 0 := by
    apply continuousAt_pi.mpr
    intro i
    cases i <;> first | exact continuousAt_const | exact trial_velocity.1.continuousAt | exact trial_velocity.2.continuousAt
  have em : ∀ᶠ t in 𝓝 (0:ℝ), Embedded (trial t) := by
    apply ct.tendsto.eventually
    rw [trial_zero]
    exact embedded_near
  filter_upwards [em.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t e ht
  refine ⟨e,trial_locked t,?_,(measurement_sharp (trial_locked t) e.1).mpr
    (Or.inr ((trial_equal t).1.trans (trial_equal t).2.symm))⟩
  have ne : t ≠ 0 := ht
  rw [trial_residual]
  positivity

assert_kernel_only trial_zero
assert_kernel_only trial_velocity
assert_kernel_only trial_locked
assert_kernel_only trial_residual
assert_kernel_only trial_order_four
assert_kernel_only trial_equal
assert_kernel_only sharp_embedded

end

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
