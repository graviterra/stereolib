import TetraStereo.Engine.RingRotorSplitMatrixBlocks

/-! # When squares are summable, divergent power cost concentrates on small smoothing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust


open Power
variable {κ : ℝ} {s d : ℕ → ℝ}

lemma square_rows (hd : ¬ Summable (fun n => d n ^ 2)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ¬ Summable (fun n => d (i n) ^ 2) ∧ ∀ n, d (i n) ≠ 0 := by
  let p := fun _ : ℕ => {j | d j ≠ 0}
  have hw (m) : ¬ Summable ((p m).indicator (fun n => d n ^ 2)) := by
    intro h
    refine hd (h.congr fun j => ?_)
    by_cases hj : d j = 0
    · simp [p,hj]
    exact indicator_of_mem hj _
  obtain ⟨i,hi,h,h₀,_⟩ := blocks (fun n => sq_nonneg (d n)) p (fun _ _ _ => le_rfl) hw
  exact ⟨i,hi,h,h₀⟩

lemma cheap_off (hk : κ ≤ 2) (hd : Summable (fun n => d n ^ 2))
    (hw : ¬ Summable (fun n => cost κ (s n) (d n))) {r : ℝ} (hr : 0 < r) :
    ¬ Summable ({j | d j ≠ 0 ∧ s j ≤ r}.indicator (fun n => cost κ (s n) (d n))) := by
  intro h
  let p := {j | d j ≠ 0 ∧ s j ≤ r}
  let w := fun n => cost κ (s n) (d n)
  have hb : Summable (pᶜ.indicator w) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hd.div_const (r^(2-κ)))
    · by_cases hj : j ∈ p
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hj)]
      rw [indicator_of_mem (mem_compl hj)]
      by_cases hz : d j = 0
      · simp [w,cost,hz]
      exact cost_nonneg (hr.trans (lt_of_not_ge fun hs => hj ⟨hz,hs⟩)).le _ _
    · by_cases hj : j ∈ p
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hj)]
        positivity
      rw [indicator_of_mem (mem_compl hj)]
      by_cases hz : d j = 0
      · simp [w,cost,hz]
      have hu : r ≤ s j := le_of_lt (lt_of_not_ge fun hs => hj ⟨hz,hs⟩)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (rpow_le_rpow hr.le (hu.trans (le_add_of_nonneg_right (abs_nonneg _))) (sub_nonneg.mpr hk))
  refine hw ((h.add hb).congr fun j => ?_)
  change p.indicator w j + pᶜ.indicator w j = w j
  by_cases hj : j ∈ p <;> simp [hj]

theorem thin (hk : κ ≤ 2) (hs : ∀ n, 0 ≤ s n)
    (hd : Summable (fun n => d n ^ 2)) (hw : ¬ Summable (fun n => cost κ (s n) (d n))) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ¬ Summable (fun n => cost κ (s (i n)) (d (i n))) ∧
      (∀ n, d (i n) ≠ 0) ∧ Tendsto (s ∘ i) atTop (𝓝 0) := by
  let p := fun m : ℕ => {j | d j ≠ 0 ∧ s j ≤ 1/((m:ℝ)+1)}
  have ha : Antitone p := by
    intro m n h j hj
    exact ⟨hj.1,hj.2.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add (by exact_mod_cast h) le_rfl))⟩
  obtain ⟨i,hi,hd',h₀,he⟩ := blocks (fun n => cost_nonneg (hs n) κ (d n)) p ha
    (fun m => cheap_off hk hd hw (by positivity))
  refine ⟨i,hi,hd',fun n => (h₀ n).1,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hv : 1 / ((m:ℝ)+1) < ε := (div_lt_iff₀' (by positivity)).mpr
    ((div_lt_iff₀ hε).mp (show 1/ε < (m:ℝ)+1 by linarith))
  filter_upwards [he m] with n hn
  rw [Function.comp_apply,Real.dist_eq,sub_zero,abs_of_nonneg (hs _)]
  exact hn.2.trans_lt hv

assert_kernel_only square_rows
assert_kernel_only thin
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
