import TetraStereo.Engine.RingRotorSplitDepthNewEnough

/-! # Certifying the original molecular score by a deterministic range -/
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

omit [MeasurableSpace Ω] in
theorem pos_height (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    pos X n ω = height (initial (listRatio X ω) n) := by
  simp [height,initial,List.map_map,Function.comp_def,listRatio,ratios,pos,walk,word]

omit [MeasurableSpace Ω] in
theorem range_extremes (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    high X n ω ∈ heights (initial (listRatio X ω) n) ∧
    low X n ω ∈ heights (initial (listRatio X ω) n) := by
  have hp (j : ℕ) : pos X j ω ∈ heights (initial (listRatio X ω) j) :=
    ⟨_,List.prefix_refl _,pos_height X ω j⟩
  induction n with
  | zero => rw [high,low,← pos_zero (X := X) ω]; exact ⟨hp _,hp _⟩
  | succ n ih =>
    have h : initial (listRatio X ω) n <+: initial (listRatio X ω) (n+1) :=
      ⟨[listRatio X ω n],by simp [initial,List.range_succ]⟩
    have he : heights (initial (listRatio X ω) n) ⊆ heights (initial (listRatio X ω) (n+1)) := by
      rintro _ ⟨u,hu,hx⟩
      exact ⟨u,hu.trans h,hx⟩
    rw [low,high]
    have hm := hp (n+1)
    constructor
    · rcases max_choice (high X n ω) (pos X (n+1) ω) with z|z <;> rw [z]
      exact he ih.1
      exact hm
    · rcases min_choice (low X n ω) (pos X (n+1) ω) with z|z <;> rw [z]
      exact he ih.2
      exact hm

theorem smallness (_ha : 0 ≤ a) (K : ℝ) :
    ∀ᶠ L in atTop, a * (exp (-(2*L)) * cap a K) ≤ 2 * exp (-K) := by
  have ht : Tendsto (fun L : ℝ => exp (-(2*L))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have he := (ht.mul_const (cap a K)).const_mul a
  simp only [zero_mul,mul_zero] at he
  exact he.eventually (ge_mem_nhds (by positivity))
assert_kernel_only range_extremes
assert_kernel_only smallness
end TetraStereo.Engine.RingSaddle.Depth
