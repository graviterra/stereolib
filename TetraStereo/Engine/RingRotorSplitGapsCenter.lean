import TetraStereo.Engine.RingRotorSplitGapsTable

/-! # The physical center has macroscopic distance from both cutoff points -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {u w k : ℕ → ℕ}
  {α a b c p q r l h z : ℝ} {up : Bool}

def switchPatch (up : Bool) (u w k : ℕ → ℕ) (l h : ℝ) (L : ℕ → ℝ) (n : ℕ) : Patch :=
  ⟨up,u n,w n,k n,l*L n,h*L n⟩

theorem SwitchTable.center (ht : SwitchTable up a b c p q r z)
    (x : Rates L α S (fun _ => 0) u a p) (y : Rates L α S u w b q)
    (k : ℕ → ℕ) (l h : ℝ) :
    Tendsto (fun n => (switchPatch up u w k l h L n).center α (S n) / L n) atTop (𝓝 z) := by
  cases up <;> simp only [SwitchTable,Bool.false_eq_true,↓reduceIte] at ht <;>
    obtain ⟨_,_,_,_,rfl⟩ := ht
  · simpa only [switchPatch,Patch.center,dominant,bottleneck,Bool.false_eq_true,↓reduceIte,
      div_div_eq_mul_div,div_div] using (y.dir.mul x.res).2
  · simpa only [switchPatch,Patch.center,dominant,bottleneck,↓reduceIte,div_div]
      using (x.dir.mul y.res).2

variable {X : ℕ → ℝ}

theorem large_of_scale (hL : Tendsto L atTop atTop)
    (hx : Tendsto (fun n => X n/L n) atTop (𝓝 a)) (ha : 0 < a) : Tendsto X atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    ((tendsto_const_nhds (x:=m)).div_atTop hL).eventually_lt hx ha] with n hn hm
  exact ((div_lt_div_iff_of_pos_right hn).mp hm).le

theorem margins (hL : Tendsto L atTop atTop) (hl : l < z) (hh : z < h)
    (hx : Tendsto (fun n => X n/L n) atTop (𝓝 z)) :
    Tendsto (fun n => X n-l*L n) atTop atTop ∧
    Tendsto (fun n => h*L n-X n) atTop atTop := by
  constructor
  · refine large_of_scale hL ?_ (sub_pos.mpr hl)
    refine (hx.sub (tendsto_const_nhds (x:=l))).congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div,mul_div_cancel_right₀ _ hn.ne']
  · refine large_of_scale hL ?_ (sub_pos.mpr hh)
    refine ((tendsto_const_nhds (x:=h)).sub hx).congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div,mul_div_cancel_right₀ _ hn.ne']

theorem logistic_ends (hL : Tendsto L atTop atTop) (hl : l < z) (hh : z < h)
    (hx : Tendsto (fun n => X n/L n) atTop (𝓝 z)) :
    Tendsto (fun n => |logistic (X n) (h*L n) - logistic (X n) (l*L n) - 1|)
      atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := margins hL hl hh hx
  have top : Tendsto (fun n => logistic (X n) (h*L n)) atTop (𝓝 1) := by
    have t := tendsto_exp_atBot.comp (h₂.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
    simpa only [logistic,Function.comp_def,add_zero,div_one] using
      (tendsto_const_nhds (x:=(1:ℝ))).div (t.const_add 1) (by norm_num)
  have bot : Tendsto (fun n => logistic (X n) (l*L n)) atTop (𝓝 0) := by
    have t := tendsto_exp_atTop.comp (h₁.const_mul_atTop (by norm_num : (0:ℝ)<2))
    refine ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)) t)).congr ?_
    intro n
    simp [logistic,neg_mul,← mul_neg]
  simpa only [sub_zero,sub_self,abs_zero] using ((top.sub bot).sub_const 1).abs

assert_kernel_only logistic_ends

end TetraStereo.Engine.RingSaddle.Profile.Block
