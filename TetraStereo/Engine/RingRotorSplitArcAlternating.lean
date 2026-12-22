import TetraStereo.Engine.RingRotorSplitArcDecoder

/-! # Recovering the terminal shortfall from ordered switch ranges -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock Spectrum Extrema

def offsetSum (r : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, (-1:ℝ)^i * r i

variable {f : ℝ → ℝ} {c s : ℝ} {r : ℕ → ℝ}

theorem offset_limit (hf : Path f) (h₀ : f 0 = 0) (hc : 0 < c)
    (hu : f (hit f c) = high f c) (hs : high f c = c-s)
    (hr : Good r) (hb : r 0 < c) (he : range r = {u | Switch f u}) :
    Tendsto (offsetSum r) atTop (𝓝 s) := by
  have ht (i : ℕ) : Switch f (r i) := by
    change r i ∈ {u | Switch f u}
    rw [← he]
    exact mem_range_self i
  have hh (n : ℕ) : 1 - 2 * mark f (r n) = (-1:ℝ)^n ∧
      f (hit f (r n)) = offsetSum r n - s := by
    induction n with
    | zero =>
      have h : Extrema.turns f (r 0) c = {r 0} := by
        ext x
        constructor
        · rintro ⟨hx,hv⟩
          obtain ⟨j,rfl⟩ := (show x ∈ range r from he.symm ▸ hv)
          exact le_antisymm (hr.2.1.antitone (Nat.zero_le j)) hx.1
        · rintro rfl
          exact ⟨⟨le_rfl,hb⟩,ht _⟩
      have hm : mark f c = 1 := if_pos hu
      have hq := hf.opposite (hr.1 0) hb.le h
      rcases hf.record_pair (hr.1 0) hb h with ⟨_,_,hl⟩|⟨hn,_⟩
      · simp only [offsetSum,Finset.range_zero,Finset.sum_empty,pow_zero]
        constructor <;> linarith [hf.range_eq hc.le]
      · linarith
    | succ n ih =>
      have hn := hr.2.1 (Nat.lt_succ_self n)
      have h : Extrema.turns f (r (n+1)) (r n) = {r (n+1)} := by
        ext x
        constructor
        · rintro ⟨hx,hv⟩
          obtain ⟨j,rfl⟩ := (show x ∈ range r from he.symm ▸ hv)
          have hj : n < j := lt_of_not_ge fun e => hx.2.not_ge (hr.2.1.antitone e)
          exact le_antisymm (hr.2.1.antitone hj) hx.1
        · rintro rfl
          exact ⟨⟨le_rfl,hn⟩,ht _⟩
      have hq := hf.opposite (hr.1 _) hn.le h
      constructor
      · rw [pow_succ,← ih.1]
        linarith
      · rw [offsetSum,Finset.sum_range_succ,← offsetSum,← ih.1]
        rcases hf.record_pair (hr.1 _) hn h with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;>
          rw [ha] <;> linarith [hf.range_eq (hr.1 n).le,ih.2]
  have hu' : Tendsto r atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (hr.1 _).le] using hr.2.2.tendsto_atTop_zero.sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hu'
  rw [Real.dist_eq,← (hh n).2]
  have h := hf.diam (hr.1 n).le (u := hit f (r n)) (s := 0)
    ⟨hf.hit_nonneg _,le_rfl⟩ ⟨le_rfl,hf.hit_nonneg _⟩
  simpa [h₀] using h

assert_kernel_only offset_limit
end TetraStereo.Engine.RingSaddle.Wiener
