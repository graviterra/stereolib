import TetraStereo.Engine.RingRotorSplitRetroBand

/-! # A descent shielded from the old maximum closes the retrospective record -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Mirror

omit [MeasurableSpace Ω] in
theorem suffix_gain (ha : 0 ≤ a) (ha' : a < 1)
    (hs : a*(exp (-(2*L))*cap a K) ≤ 2*exp (-K))
    {n k : ℕ} (hi : n < k) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    (hk : pos X k ω ≤ h-L) (hp : ∀ j, n ≤ j → j < k → pos X j ω ≤ h) :
    target X a L ω - score X a L n ω ≤ 4*((k:ℝ)+1) * exp (2*h) := by
  obtain ⟨he,_,hb,he'⟩ := noise_path ha ω hw hs
  rw [sub_le_iff_le_add]
  unfold target total
  apply ciSup_le
  intro i
  refine le_trans (increasing ha (exp_pos _) (r := listRatio X ω) (fun _ => exp_pos _)
    (show i ≤ n+i by omega)) ?_
  rw [← sub_le_iff_le_add]
  have hh := propagate ha he he' 0 n i
  have hy := cut_cost (x := fun i => X i ω) ha ha'.le he hb n i k hi hk hp
  dsimp only at hh
  rw [Nat.zero_add,show walk (fun j => X j ω) 0 = 0 from pos_zero ω,
    mul_zero,exp_zero,mul_one] at hh
  have ht := hh.trans hy
  simp only [calibrated,listRatio,Launch.symmetric_prefix] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (exp_pos _).le)

omit [MeasurableSpace Ω] in
theorem lower_catches (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1)
    (hL : 0 < L) (hs : a*(exp (-(2*L))*cap a K) ≤ 2*exp (-K))
    {n k N : ℕ} (hn : n ≤ k) (hN : k ≤ N) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    (hq : 4*cap a K*(charge a K N)^2 < (1-β) * exp (2*δ))
    (hr : span X n ω < L) (hd : 0 < δ)
    (hk : pos X k ω < high X n ω - δ - L)
    (hp : ∀ j, n ≤ j → j < k → pos X j ω ≤ high X n ω - δ) :
    hindsight X a β L ω ≤ n := by
  have hi : n < k := lt_of_le_of_ne hn (by
    rintro rfl
    have he := (draw_bounds X n ω).2
    unfold draw at he
    linarith only [he,hr,hd,hk])
  have he : 0 < draw X n ω := by
    by_contra! h
    have he := hp n le_rfl hi
    unfold draw at h
    linarith
  have hh := fail_compare (suffix_gain ha ha' hs hi hw hk.le hp)
    (lower_score ha hL hs (hn.trans hN) hw hr he)
    (charge_mono a K hN).1 (zero_lt_one.trans (charge_gt _ _ _))
    (zero_lt_one.trans_le (cap_ge ha K)) (sub_pos.mpr hb') hq
  have hx : score X a L n ω ≤ target X a L ω :=
    partial_le ha ha' (exp_pos _) (r := listRatio X ω) (fun _ => exp_pos _) _
  exact (retrospect X L ha ha' hb' ω).2 _ (by
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hb'.le) (sub_nonneg.mpr hx)])

assert_kernel_only suffix_gain
assert_kernel_only lower_catches

end TetraStereo.Engine.RingSaddle.Depth
