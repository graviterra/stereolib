import TetraStereo.Engine.RingRotorSplitBiasNewNoisy

/-! # Both resolutions of the binary molecular precision experiment -/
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

/-- The grid uses T = L^(1/4). Both experiments evaluate the same response
on the same independent binary schedule, allowing any N ≥ L³. -/
theorem two_resolutions (P : Process μ ℱ B) (hα : 0 < α) (L N : ℕ → ℕ)
    (hl : ∀ n, 2 < L n) (ht : Tendsto L atTop atTop) (hn : ∀ n, (L n)^3 ≤ N n)
    (ν : (n : ℕ) → ℝ → Measure (Word (N n))) [∀ n d, IsProbabilityMeasure (ν n d)]
    (hν : ∀ n δ, δ ∈ Icc (1:ℝ) 2 → Binary (ν n δ) (L n) δ) :
    let T := fun n => √(√(L n))
    let G := fun n d => finiteLaw hα (L n)
      (levels (T n) (by dsimp [T]; have := hl n; positivity)) (1/(T n)^2) (ν n d)
    (∃ S : Set ℝ, S.Countable ∧ ∀ c ∉ S,
      let Q := fun n d => (ν n d).map (single α hα (L n) c)
      Tendsto (fun n => deficiency P.curveLaw (Q n)) atTop (𝓝 1) ∧
      Tendsto (fun n => deficiency (Q n) P.curveLaw) atTop (𝓝 0)) ∧
    Tendsto (fun n => deficiency P.curveLaw (G n)) atTop (𝓝 0) ∧
    Tendsto (fun n => deficiency (G n) P.curveLaw) atTop (𝓝 0) := by
  intro T G
  have hp (n) : 0 < L n := (show 0 < 2 by decide).trans (hl n)
  have hk : Tendsto (fun n => (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  constructor
  · refine exact_reading P α hα N (fun n => (pow_pos (hp n) 3).trans_le (hn n))
      (fun n => L n) (fun n => Nat.cast_pos.mpr (hp n)) ?_ ν (fun n δ hd => (hν n δ hd).clock)
    refine squeeze_zero (fun n => by positivity) (g := fun n => 1/(L n:ℝ)) ?_
      (tendsto_const_nhds.div_atTop hk)
    intro n
    have hpos : 0 < (L n:ℝ) := by exact_mod_cast hp n
    have hn' : (L n:ℝ)^3 ≤ N n := by exact_mod_cast hn n
    change (L n:ℝ)^2/N n ≤ 1/(L n:ℝ)
    rw [div_le_div_iff₀ ((pow_pos hpos 3).trans_le hn') hpos,one_mul,← pow_succ]
    exact hn'
  refine molecular_equivalence P hα T (fun n => L n)
    (fun n => by dsimp [T]; have := hp n; positivity)
    (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hk)) ?_ N
    (fun n => ⟨_,hn n,by simp⟩) ν hν
  intro n
  unfold T
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]

assert_kernel_only two_resolutions
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
