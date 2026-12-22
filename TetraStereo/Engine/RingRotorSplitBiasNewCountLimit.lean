import TetraStereo.Engine.RingRotorSplitBiasNewIntensity

/-! # Convergence of the expected occupied-cell count to the intensity integral -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

open GridWeight

def expectedMesh (x c d : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), grid c d n j *
    (cothScale x (grid c d n j) - cothScale x (grid c d n (j+1)))

theorem expectedMesh_bounds (hx : 0 < x) (hc : 0 < c) (hd : c < d) (n : ℕ) :
    (∫ u in c..d, turnIntensity x u) - expectedMesh x c d n ∈
      Icc 0 ((d-c)/((n:ℝ)+1) * (cothScale x c - cothScale x d)) := by
  let r := grid c d n
  let f := fun j => cothScale x (r j)
  have he : (∫ u in c..d, turnIntensity x u) =
      ∑ j ∈ Finset.range (n+1), ∫ u in r j..r (j+1), turnIntensity x u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ =>
      turnIntensity_int hx (grid_point_pos hc hd n j) (grid_lt hd n j))]
    simp
  have hh : cothScale x c - cothScale x d =
      ∑ j ∈ Finset.range (n+1), (f j - f (j+1)) := by
    rw [Finset.sum_range_sub']
    simp [f,r]
  rw [he,hh,expectedMesh,← Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro j _
    exact sub_nonneg.mpr (turnIntegral_bounds hx
      (grid_point_pos hc hd n j) (grid_lt hd n j)).1
  apply Finset.sum_le_sum
  intro j _
  have hb := (turnIntegral_bounds hx (grid_point_pos hc hd n j) (grid_lt hd n j)).2
  rw [← grid_diff c d n j]
  unfold f r
  linarith

theorem expectedMesh_limit (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    Tendsto (expectedMesh x c d) atTop (𝓝 (∫ u in c..d, turnIntensity x u)) := by
  have hh : Tendsto (fun n : ℕ => (d-c)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one (n:ℝ)).le)
      tendsto_natCast_atTop_atTop)
  have h := hh.mul_const (cothScale x c - cothScale x d)
  rw [zero_mul] at h
  have he : Tendsto (fun n => (∫ u in c..d, turnIntensity x u) - expectedMesh x c d n)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (expectedMesh_bounds hx hc hd n).1)
      (fun n => (expectedMesh_bounds hx hc hd n).2)
  simpa using tendsto_const_nhds (x := ∫ u in c..d, turnIntensity x u) |>.sub he

assert_kernel_only expectedMesh_limit
end TetraStereo.Engine.RingSaddle.Wiener
