import TetraStereo.Engine.RingRotorSplitBiasNewPosterior

/-! # Approximate sufficiency of the quantized likelihood signature -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ}

theorem count_cells (P : Process μ ℱ B) (ε d : ℝ) {E : Set RangeData}
    (hE : MeasurableSet E) :
    ∑ i, (P.curveLaw d).real (cell P ε i ∩ E) = (P.curveLaw d).real E := by
  have hu : (⋃ i, cell P ε i ∩ E) = E := by
    ext a
    simp [cell]
  have hd : Pairwise (fun i j => Disjoint (cell P ε i ∩ E) (cell P ε j ∩ E)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro a hi hj
    exact hij ((show mark P ε a = i from hi.1).symm.trans (show mark P ε a = j from hj.1))
  rw [← measureReal_iUnion_fintype hd (fun i => (cell_meas P ε i).inter hE),hu]

theorem mass_cells (P : Process μ ℱ B) (ε d : ℝ) :
    ∑ i, (P.curveLaw d).real (cell P ε i) = 1 := by
  simpa using count_cells P ε d MeasurableSet.univ

theorem law_grid (P : Process μ ℱ B) (he : 0 < ε) (k : Bin ε)
    (i : Tag ε) {E : Set RangeData} (hE : MeasurableSet E) :
    let d := grid ε k
    (P.curveLaw d).real (cell P ε i) * (regen P ε i).real E ≤
      (P.curveLaw d).real (cell P ε i ∩ E) + ε * (P.curveLaw 1).real (cell P ε i) := by
  intro d
  have h₁ := (cell_mass P he i k (cell_meas ..) le_rfl).2
  have h₂ := (cell_mass P he i k ((cell_meas ..).inter hE) inter_subset_left).1
  apply (mul_le_mul_of_nonneg_right h₁ measureReal_nonneg).trans
  rw [mul_right_comm,regen_mass]
  have h₃ := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := P.curveLaw 1) (show cell P ε i ∩ E ⊆ cell P ε i from inter_subset_left)) he.le
  unfold d
  linarith

theorem law_tag (P : Process μ ℱ B) (he : 0 < ε) (hδ : δ ∈ Icc (1:ℝ) 2)
    {E : Set RangeData} (hE : MeasurableSet E) :
    ∑ i, (P.curveLaw δ).real (cell P ε i) * (regen P ε i).real E ≤
      (P.curveLaw δ).real E + 3*ε := by
  obtain ⟨k,hk,hk'⟩ := grid_close he hδ
  have h₁ := grid_mem he k
  let d := grid ε k
  have hc (i : Tag ε) :
      (P.curveLaw δ).real (cell P ε i) * (regen P ε i).real E ≤
        (P.curveLaw d).real (cell P ε i ∩ E) + ε * (P.curveLaw 1).real (cell P ε i)
          + ε * (P.curveLaw d).real (cell P ε i) := by
    have hm := cell_meas P ε i
    have hp := P.upper_bound (one_pos.trans_le h₁.1) hk hm
    have hu : (P.curveLaw δ).real (cell P ε i) ≤
        (P.curveLaw d).real (cell P ε i) + ε * (P.curveLaw d).real (cell P ε i) := by
      apply le_of_mul_le_mul_left _ (one_pos.trans_le h₁.1)
      unfold d
      nlinarith [mul_le_mul_of_nonneg_right hk'
        (measureReal_nonneg (μ := P.curveLaw (grid ε k)) (s := cell P ε i)),
        mul_le_mul_of_nonneg_right h₁.1 (show 0 ≤ ε * (P.curveLaw (grid ε k)).real (cell P ε i)
          from mul_nonneg he.le measureReal_nonneg)]
    apply (mul_le_mul_of_nonneg_right hu measureReal_nonneg).trans
    rw [add_mul]
    exact add_le_add (law_grid P he k i hE)
      (mul_le_of_le_one_right (mul_nonneg he.le measureReal_nonneg) measureReal_le_one)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,count_cells P ε d hE,← Finset.mul_sum,
      ← Finset.mul_sum,mass_cells,mass_cells]
  have h := P.tv_one hδ.1 h₁.1 hE
  rw [abs_of_nonpos (sub_nonpos.mpr hk)] at h
  unfold d
  linarith [(abs_le.mp h).2]

assert_kernel_only law_tag
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
