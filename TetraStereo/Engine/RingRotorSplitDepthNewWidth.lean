import TetraStereo.Engine.RingRotorSplitDepthNewCert

/-! # The certificate is attained by range L plus a constant -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Mirror
variable {β : ℝ}

theorem shift {q : ℝ} (hq : 0 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ L x : ℝ, L+D ≤ x →
      1/(1+exp (-(2*L))/2 * exp (2*x)) ≤ q := by
  obtain ⟨D,hd,he⟩ := ((eventually_gt_atTop 0).and
    (tendsto_exp_atTop.eventually (eventually_ge_atTop (2/q)))).exists
  refine ⟨D,hd,?_⟩
  intro L x hx
  have hp := he.trans (exp_le_exp.mpr (show D ≤ -(2*L)+2*x by linarith))
  rw [exp_add,div_le_iff₀ hq] at hp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hp,hq]

omit [MeasurableSpace Ω] in
theorem by_range (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in atTop,
      ∀ (X : ℕ → Ω → ℝ) (ω : Ω), (∀ i, |X i ω| ≤ K) →
        ∀ n, L+D ≤ span X n ω → β ≤ fraction X a L n ω := by
  have hd := offset_pos ha ha'
  have hf := floor_pos ha K
  obtain ⟨D,hD,hq⟩ := shift (div_pos (mul_pos (sub_pos.mpr hb') hf) (add_pos hf hd))
  refine ⟨D,hD,?_⟩
  filter_upwards [smallness ha K,eventually_gt_atTop 0] with L hs hL
  intro Y ω hw n hn
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,span,high,low] at hn
    linarith
  let t := exp (-(2*L))
  have ht : 0 < t := exp_pos _
  let z := listRatio Y ω
  have hz : ∀ i, 0 < z i := fun _ => exp_pos _
  let rs := initial z n
  have hr := initial_pos hz n
  have hnz : rs ≠ [] := by simp [rs,initial,hn'.ne']
  have hc : ∀ u ∈ rs, a * (t * weight a u) / u ≤ 2 := by
    intro u hu
    rw [div_le_iff₀ (hr _ hu)]
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hl,hu⟩ := abs_le.mp (hw i)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weight_cap ha hu) ht.le) ha).trans
        (hs.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl) (by norm_num)))
  obtain ⟨M,m,hM,hm⟩ := extrema rs
  have he := range_extremes Y ω n
  have hmk : L+D ≤ M-m := hn.trans (sub_le_sub (hM.2 he.1) (hm.2 he.2))
  have hg := (after_extrema ha ht hnz hr hM hm hc).trans (hq _ _ hmk)
  have hh : remGap a t rs = t * (1/t+(offset a)^2 -
      (value a t z n + offset a)*(value a t (dual z) n + offset a)) := by
    rw [dual_value hz]
    rfl
  have hy : 0 ≤ value a t (dual z) n := nonneg ha ht (initial_pos (dual_pos hz) _)
  have hu := (total_pos ha ha' ht hz).trans_le (upper_bound ha ha' ht hz n)
  exact enough ht hd hb hb' hf (floor_score ha hL hw hn') hy hh hg hu

assert_kernel_only by_range
end TetraStereo.Engine.RingSaddle.Depth
