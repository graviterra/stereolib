import TetraStereo.Engine.RingRotorSplitBiasNewWNodes

/-! # Uniform convergence of polygonal sampling for every continuous path -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
variable {n j : ℕ}

theorem cell_distance (hn : 0 < n) (t : Interval) (hj : j < n)
    (h : t.val*n ∈ Icc (j:ℝ) (j+1)) :
    dist (samplePoint n j) t ≤ 1/n ∧ dist (samplePoint n (j+1)) t ≤ 1/n := by
  have hp : 0 < (n:ℝ) := by positivity
  have he (i : ℕ) (hi : i ≤ n) :
      dist (samplePoint n i) t ≤ 1/n ↔ |(i:ℝ)-t.val*n| ≤ 1 := by
    change dist (samplePoint n i).val t.val ≤ 1/n ↔ _
    rw [Real.dist_eq, samplePoint_eq hn hi,div_sub' hp.ne',mul_comm (n:ℝ) t.val,abs_div,
      abs_of_pos hp,div_le_div_iff_of_pos_right hp]
  rw [he _ hj.le,he _ hj,Nat.cast_succ,abs_le,abs_le]
  constructor <;> constructor <;> linarith [h.1,h.2]

lemma interpolated_dist {a b x α ε : ℝ} (ha : dist a x < ε)
    (hb : dist b x < ε) (hα : α ∈ Icc (0:ℝ) 1) :
    dist ((1-α)*a+α*b) x < ε := by
  rw [Real.dist_eq,abs_lt] at ha hb ⊢
  rcases hα.1.eq_or_lt with rfl|h
  · simpa using ha
  constructor
  · linarith only [mul_lt_mul_of_pos_left hb.1 h,
      mul_le_mul_of_nonneg_left ha.1.le (sub_nonneg.mpr hα.2)]
  linarith only [mul_lt_mul_of_pos_left hb.2 h,
    mul_le_mul_of_nonneg_left ha.2.le (sub_nonneg.mpr hα.2)]

theorem continuous_nodal (n : ℕ) : Continuous (nodal n) :=
  continuous_pi fun _ => continuous_eval_const _

theorem polygon_converges (f : C(Interval,ℝ)) :
    Tendsto (fun n => polygon n (nodal n f)) atTop (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with n h hn
  refine (ContinuousMap.dist_lt_iff hε).mpr fun t => ?_
  obtain ⟨j,hj,hm⟩ := polygon_index hn t
  obtain ⟨ha,hb⟩ := cell_distance hn t hj hm
  rw [polygon_eval hn _ _ hj hm]
  exact interpolated_dist (hd (ha.trans_lt h)) (hd (hb.trans_lt h))
    ⟨sub_nonneg.mpr hm.1, by linarith [hm.2]⟩

assert_kernel_only continuous_nodal
assert_kernel_only polygon_converges
end TetraStereo.Engine.RingSaddle.Width
