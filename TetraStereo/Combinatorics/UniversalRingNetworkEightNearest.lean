import TetraStereo.Combinatorics.UniversalRingNetworkEightTranslate
import TetraStereo.Combinatorics.UniversalRingNetworkEightLower
import TetraStereo.Combinatorics.UniversalRingNetworkEightTrial

/-!
# The exact distance to closure with no frame fixed

The supremum over site displacements is the metric on placements.
The target ranges over all injective exact realizations. It can move
every site, and no spatial alignment is prescribed.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
variable {q : Site → V}

theorem free_nearest (h : Locked released base q) (inj : Function.Injective q) :
    ∃ z w, Correction q z ∧ Locked Bond base w ∧ Function.Injective w ∧
      dist q w = dist q z / 2 ∧ 8 * dist q w ^ 2 = cost q ∧
      (∀ t, Correction q t → dist q z ≤ dist q t) ∧
      (∀ t, Locked Bond base t → Function.Injective t → dist q w ≤ dist q t) ∧
      dist q w ^ 4 ≤ 9/8 * (table q (u,v) - 9) := by
  obtain ⟨z,c,move,eq,bd⟩ := correction h inj
  obtain ⟨w,l,i,_,d,free⟩ := half_repair c move eq
  refine ⟨z,w,c,l,i,d,free,?_,?_,?_⟩
  · intro t ht
    have low := correction_lower_bound h inj ht
    rw [← eq] at low
    nlinarith only [low,show 0 ≤ dist q t from dist_nonneg]
  · intro t ht it
    have low := free_lower_bound h inj ht it
    rw [← free] at low
    nlinarith only [low,show 0 ≤ dist q t from dist_nonneg]
  rw [d]
  linarith only [bd]

theorem embedded_nearest :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Site → V, table q ∈ Metric.ball (table base) δ →
      Locked released base q → Embedded q ∧
      ∃ w, Locked Bond base w ∧ Embedded w ∧ 8 * dist q w ^ 2 = cost q ∧
        (∀ t, Locked Bond base t → Function.Injective t → dist q w ≤ dist q t) := by
  obtain ⟨δ,pos,ok⟩ := embedded_correction
  refine ⟨δ,pos,fun q near lock => ?_⟩
  obtain ⟨e,z,ez,c,move,eq,_⟩ := ok q near lock
  obtain ⟨w,l,_,t,_,free⟩ := half_repair c move eq
  refine ⟨e,w,l,ez.transport t.symm,free,fun y hy iy => ?_⟩
  have low := free_lower_bound lock e.1 hy iy
  rw [← free] at low
  nlinarith only [low,show 0 ≤ dist q y from dist_nonneg]

/-- Equality in the optimal quartic estimate is attained by embedded
repairs of embedded near-misses with strictly positive residual. -/
theorem sharp_nearest :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Embedded (trial t) ∧ Locked released base (trial t) ∧
      0 < table (trial t) (u,v) - 9 ∧
      ∃ w, Locked Bond base w ∧ Embedded w ∧
        (∀ y, Locked Bond base y → Function.Injective y → dist (trial t) w ≤ dist (trial t) y) ∧
        dist (trial t) w ^ 4 = 9/8 * (table (trial t) (u,v) - 9) := by
  obtain ⟨δ,pos,ok⟩ := embedded_nearest
  have ct : ContinuousAt trial 0 := by
    apply continuousAt_pi.mpr
    intro i
    cases i <;> first | exact continuousAt_const | exact trial_velocity.1.continuousAt | exact trial_velocity.2.continuousAt
  have near : ∀ᶠ t in 𝓝 (0:ℝ), table (trial t) ∈ Metric.ball (table base) δ := by
    have target : ∀ᶠ q in 𝓝 (trial 0), table q ∈ Metric.ball (table base) δ := by
      rw [trial_zero]
      exact (continuous_table.tendsto _).eventually (Metric.ball_mem_nhds _ pos)
    exact ct.tendsto.eventually target
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,sharp_embedded] with t small e
  obtain ⟨emb,l,err,sharp⟩ := e
  obtain ⟨_,w,exact',safe,eq,low⟩ := ok _ small l
  refine ⟨emb,l,err,w,exact',safe,low,?_⟩
  change cost (trial t) ^ 2 = _ at sharp
  rw [← eq] at sharp
  linarith only [sharp]

assert_kernel_only free_nearest
assert_kernel_only embedded_nearest
assert_kernel_only sharp_nearest

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
