import TetraStereo.Engine.RingRotorSplitBiasNewQuarter

/-! # Asymptotic equivalence of the actual molecular and limiting noisy panels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}


variable [IsProbabilityMeasure μ]

theorem quarter_zero (α : ℝ) : Tendsto (quarterError α) atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hp (k : ℕ) (hk : k ≠ 0) : Tendsto (fun t : ℝ => 4/t^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)
  have hc : Tendsto (fun t : ℝ => ((4 + log (2*(1+α)^2))/4)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((hp 4 (by norm_num)).add (hc.add (hl.const_mul 3))).add (hp 8 (by norm_num))
  simp only [mul_zero,add_zero] at h
  refine h.congr ?_
  intro t
  unfold quarterError
  ring

theorem molecular_equivalence (P : Process μ ℱ B) (hα : 0 < α) (T L : ℕ → ℝ) (ht : ∀ n, 0 < T n)
    (h : Tendsto T atTop atTop) (hl : ∀ n, L n = (T n)^4)
    (N : ℕ → ℕ) (hn : ∀ n, ∃ M ≤ N n, (M:ℝ) = (L n)^3)
    (ν : (n : ℕ) → ℝ → Measure (Word (N n))) [∀ n d, IsProbabilityMeasure (ν n d)]
    (hν : ∀ n δ, δ ∈ Icc (1:ℝ) 2 → Binary (ν n δ) (L n) δ) :
    let G := fun n d => finiteLaw hα (L n) (levels (T n) (ht n)) (1/(T n)^2) (ν n d)
    Tendsto (fun n => deficiency P.curveLaw (G n)) atTop (𝓝 0) ∧
      Tendsto (fun n => deficiency (G n) P.curveLaw) atTop (𝓝 0) := by
  intro G
  refine noisy_equivalence P (mesh_covers T ht h) (r := fun n => 1/(T n)^2)
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by norm_num)).comp h)) G ?_
  intro e he
  filter_upwards [h.eventually (eventually_ge_atTop 2),
    ((quarter_zero α).comp h).eventually (gt_mem_nhds he)] with n hn' hh
  intro d hd E hE
  obtain ⟨M,hMN,hM⟩ := hn n
  exact (quarter_tv P hα (ht n) hn' (hl n) hM hMN hd (hν n d hd) hE).trans hh.le

assert_kernel_only quarter_zero
assert_kernel_only molecular_equivalence
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
