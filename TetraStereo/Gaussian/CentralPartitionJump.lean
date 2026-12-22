import TetraStereo.Gaussian.RealDegreeClassification

/-!
# Graviterra — bounding a degree atom by two short supporting lines

At a proposed degree d a left test and a right test agreeing at d
give a lower bound for the mass at d. Each test need only be valid
within distance one on its own side.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Filter MeasureTheory RealDegree
open scoped Topology
variable {μ : Measure ℝ} {F : ℝ → ℝ} {d l r : ℝ}

theorem jump (h : Represents μ F)
    (a : ∀ y, d-1 ≤ y → y < d → F d - F y ≤ (d-y) * l)
    (b : ∀ y, d < y → y ≤ d+1 → (y-d) * r ≤ F y - F d) :
    r-l ≤ μ.real {d} := by
  have m := h.profile
  rw [h.atom]
  apply sub_le_sub
  · apply ge_of_tendsto (m.slopes d)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (lt_add_one d))] with y (dy : d < y) (yd : y < d+1)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr dy),mul_comm]
    exact b y dy yd.le
  apply le_of_tendsto (m.increasing.tendsto_leftLim d)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (sub_lt_self d zero_lt_one))] with y (yd : y < d) (dy : d-1 < y)
  refine (m.secant yd).trans ?_
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr yd),mul_comm]
  exact a y dy.le yd

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.jump
