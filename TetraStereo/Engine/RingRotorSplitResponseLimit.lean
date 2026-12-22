import TetraStereo.Engine.RingRotorSplitResponseSampling

/-!
# Joint pathwise convergence of the precision curve and its response

No regularity of the inverse range process is needed. In a coupling,
one event of local uniform approximation on the mesh works for every
compact positive scale interval.
-/
set_option autoImplicit false
noncomputable section
open Filter Real Set Topology MeasureTheory
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Extrema
variable {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {v T c a b d : ℝ}
  {N : ℕ → Option ℕ}

/-- All bounded time windows are eventually present. -/
def Long (N : ℕ → Option ℕ) (L : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ T ≥ 0, ∀ᶠ n in atTop, Covers (lengthAt (L n) v T) (N n)

theorem long_finite {m : ℕ → ℕ} (hl : ∀ n, 0 < L n) (hv : 0 < v)
    (hm : Tendsto (fun n => (m n : ℝ) / L n ^ 2) atTop atTop) :
    Long (fun n => some (m n)) L v := by
  intro T ht
  filter_upwards [hm.eventually (eventually_gt_atTop (T/v))] with n hn
  have hp := hl n
  change ⌊T * rate (L n) v⌋₊ < m n
  have hh : T * rate (L n) v < (m n : ℝ) := by
    rw [rate,← mul_div_assoc,mul_comm T,mul_div_assoc]
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < L n ^ 2)).mp hn
  exact (Nat.floor_lt (mul_nonneg ht (div_pos (sq_pos_of_pos hp) hv).le)).mpr hh

theorem long_full (L : ℕ → ℝ) (v : ℝ) : Long (fun _ => none) L v :=
  fun _ _ => Eventually.of_forall fun _ => trivial

theorem cost {L : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (ht : 0 ≤ T) (hl : 1 ≤ L) :
    log (2*charge a (lengthAt L v T)) ≤
    log (2*(T/v+1)*(1+a)^2) + 2*log L := by
  have hp : 0 < L := by linarith
  rw [show 2*log L = log (L^2) by rw [Real.log_pow]; norm_num, ← log_mul (by positivity) (by positivity)]
  have hk : (lengthAt L v T : ℝ) ≤ (T/v+1)*L^2 := by
    simp only [lengthAt,rate,Nat.cast_add,Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity)) 1).trans ?_
    rw [add_mul,one_mul,← mul_div_assoc,div_mul_eq_mul_div]
    exact add_le_add le_rfl (one_le_pow₀ hl)
  apply log_le_log
  · unfold charge lengthAt
    positivity
  · unfold charge
    nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (1+a))]

theorem Tracks.pointwise (h : Tracks f S L v) (hf : Extrema.Path f)
    (ha : 0 ≤ a) (hn : Long N L v) (hc : 0 < c) :
    Tendsto (fun n => height (read a (S n) (N n)) (L n) c)
      atTop (𝓝 (Extrema.high f c)) := by
  let T := hit f c
  have ht := hf.hit_nonneg c
  have hz : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  let C := log (2*(T/v+1)*(1+a)^2)
  have he := ((tendsto_const_nhds (x := C)).div_atTop h.large).add
    ((hz.comp h.large).const_mul 2)
  rw [mul_zero,add_zero] at he
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.span hf (half_pos hε) c, hn T ht, h.large.eventually (eventually_ge_atTop 1),
    he.eventually (gt_mem_nhds hε)] with n hsp hw hl hsmall
  have hp := h.scale n
  have hb := (hsp.sandwich ha (h.start n) hw).trans
    (add_le_add le_rfl (cost ha h.pos ht hl))
  rw [← sub_mul, hf.range_eq hc.le] at hb
  change C / L n + 2 * (log (L n) / L n) < ε at hsmall
  field_simp at hsmall
  change _ ≤ 2 * (ε/2 * L n) + (C + 2 * log (L n)) at hb
  rw [Real.dist_eq,height,abs_lt]
  rw [← mul_assoc 2 c] at hb
  constructor <;> field_simp <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem Tracks.curves (h : Tracks f S L v) (hf : Extrema.Path f)
    (ha : 0 ≤ a) (hn : Long N L v) (hp : ∀ n, Covers 1 (N n)) (hb : 0 < b) (hd : b ≤ d) :
    TendstoUniformlyOn (fun n => height (read a (S n) (N n)) (L n))
      (Extrema.high f) atTop (Icc b d) ∧
    Tendsto (fun n => ∫ x in b..d,
      |sensitivity (read a (S n) (N n)) (L n) x - mark f x|) atTop (𝓝 0) :=
  strong_transfer hf (fun n => unitSlope_height (read_shape _ _ _)
    (fun _ => positive ha (h.start n) (hp n)) (h.scale n)) hb hd
    (fun _ hx => h.pointwise hf ha hn (hb.trans_le hx.1))

assert_kernel_only Tracks.curves
assert_kernel_only long_finite
end TetraStereo.Engine.RingSaddle.Response.Clock
