import TetraStereo.Engine.RingRotorSplitExitStair

/-!
# Summing the diagonal cuts

For interior thresholds, both corners of every strip eventually fall on
the middle branch. The two staircases then telescope exactly, with errors
of opposite signs and magnitude 1/(2cn).
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {c t : ℝ}

def gainTail (c t : ℝ) := 1-1/(2*c)-t*(c-1)/c

theorem stair_limit (hc : 1 < c) (ht : t ∈ Ioo (0:ℝ) 1) (j : ℕ) (hj : j ≤ 1) :
    Tendsto (fun n => stair (survival c) c t n j) atTop (𝓝 (gainTail c t)) := by
  have hp := zero_lt_one.trans hc
  have hd : 0 < c-1 := by linarith
  have hw := mul_pos ht.1 hd
  have hw' : 0 < c-1-t*(c-1) := by nlinarith [ht.2]
  have hz : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => ((1/2-(j:ℝ))/c)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv := (tendsto_const_nhds (x := gainTail c t)).add he
  rw [add_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0,hz.eventually (gt_mem_nhds hw),
    hz.eventually (gt_mem_nhds hw')] with n hn h₁ h₂
  have hne : 0 < (n:ℝ) := by positivity
  have hs (i k : ℕ) (hk : k ≤ 1) :
      survival c (grid n (i+k)) (cut c t (grid n (i+j))) =
        (1-grid n (i+k))*(1-cut c t (grid n (i+j))+grid n (i+k)/c) := by
    have hc' : c*cut c t (grid n (i+j)) = grid n (i+j)+t*(c-1) :=
      mul_div_cancel₀ _ hp.ne'
    have hj' := div_le_div_of_nonneg_right (show (j:ℝ) ≤ 1 by exact_mod_cast hj) hne.le
    have hk' := div_le_div_of_nonneg_right (show (k:ℝ) ≤ 1 by exact_mod_cast hk) hne.le
    rw [branches hc,hc']
    have lo : grid n (i+k) < grid n (i+j)+t*(c-1) := by
      simp only [grid,Nat.cast_add,add_div]
      linarith [show 0 ≤ (j:ℝ)/n by positivity]
    have hi : grid n (i+j)+t*(c-1) < grid n (i+k)+c-1 := by
      simp only [grid,Nat.cast_add,add_div]
      linarith [show 0 ≤ (k:ℝ)/n by positivity]
    rw [if_neg lo.not_ge,if_neg hi.not_ge]
  let F := fun u : ℝ => (1-t*(c-1)/c)*u+(u^2/2-u)/c
  have hsum : stair (survival c) c t n j =
      ∑ i ∈ Finset.range n, (F (grid n (i+1)) - F (grid n i) + ((1/2-(j:ℝ))/c)/(n:ℝ)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    have h0 := hs i 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0,hs i 1 le_rfl]
    unfold F cut grid
    push_cast
    ring
  rw [hsum,Finset.sum_add_distrib,Finset.sum_range_sub (fun i => F (grid n i)),Finset.sum_const,Finset.card_range,
    nsmul_eq_mul, show grid n n = 1 from div_self hne.ne', show grid n 0 = 0 by simp [grid]]
  unfold gainTail F
  field_simp
  ring

assert_kernel_only stair_limit
end TetraStereo.Engine.RingSaddle.SplitExit
