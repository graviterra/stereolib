import TetraStereo.Engine.RingRotorSplitMatrixRotate

/-! # Uniform geometric tail bound starting at any restart frame -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

lemma ratio_tail {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) (hr : ρ < 1)
    (ht : Tendsto (fun n => f (n+1)/f n) atTop (𝓝 ρ)) :
    ∃ C > 0, ∀ j n : ℕ, (∑ k ∈ range n, f (j+k)) ≤ C*f j := by
  obtain ⟨r,hρ,hr'⟩ := exists_between hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hρ))
  have hs : Summable f := by
    refine summable_of_ratio_test_tendsto_lt_one hr
      (Eventually.of_forall fun n => (hf n).ne') ?_
    simpa only [Real.norm_of_nonneg (hf _).le] using ht
  have h₀ (j : ℕ) : 0 ≤ (∑' k, f (j+k)) / f j :=
    div_nonneg (tsum_nonneg fun _ => (hf _).le) (hf _).le
  let B := ∑ j ∈ range N, (∑' k, f (j+k)) / f j
  have hB : 0 ≤ B := sum_nonneg fun j _ => h₀ j
  have hp := sub_pos.mpr hr'
  refine ⟨B+1/(1-r),by positivity,fun j n => ?_⟩
  rcases lt_or_ge j N with hj|hj
  · have hs' : Summable (fun k => f (j+k)) := hs.comp_injective (fun _ _ => Nat.add_left_cancel)
    have hb : (∑' k, f (j+k)) / f j ≤ B :=
      single_le_sum (f := fun i => (∑' k, f (i+k))/f i) (fun i _ => h₀ i) (mem_range.mpr hj)
    refine (hs'.sum_le_tsum _ (fun _ _ => (hf _).le)).trans ?_
    exact ((div_le_iff₀ (hf j)).mp hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hf j).le)
  · have he : ∑ k ∈ range n, f (j+k+1) ≤ ∑ k ∈ range n, r*f (j+k) := by
      exact sum_le_sum fun k _ => ((div_lt_iff₀ (hf _)).mp (hN _ (by omega))).le
    rw [← mul_sum] at he
    have hd := sum_range_succ' (fun k => f (j+k)) n
    rw [sum_range_succ] at hd
    simp only [← Nat.add_assoc,Nat.add_zero] at hd
    refine le_trans ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (hf j).le)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
    nlinarith [hf (j+n)]

namespace Planar
variable {S : Model (Fin 2)} (H : S.Planar ρ α σ axis) (ha : a ≠ 0) (hs : S.Slow a)
include H ha hs

theorem local_decay :
    ∃ C > 0, ∀ j n : ℕ, (∑ k ∈ range n, S.decay ρ a (j+k)) ≤ C*S.decay ρ a j := by
  have hp := H.positive
  have hn (n : ℕ) := H.nonzero n ha
  refine ratio_tail (fun n => div_pos (pow_pos hp _) (pow_pos (hn n) _)) H.contract ?_
  unfold Slow at hs
  have ht := hs.const_mul ρ
  rw [mul_one] at ht
  refine ht.congr fun n => ?_
  rw [decay,decay,pow_succ]
  have h₁ := hn n
  have h₂ := hn (n+1)
  field_simp
  rw [pow_succ']

assert_kernel_only local_decay
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
