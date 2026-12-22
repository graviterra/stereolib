import TetraStereo.Engine.RingRotorSplitRetroSum

/-! # Summing the cubic identity until the end of the prefix window -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable {N : ℕ}

omit [MeasurableSpace Ω] in
theorem coupon_bound (hr : 0 < r) (hn : ∀ ω, V ω ≤ N) (hs : ∀ ω, ∀ i < V ω, span X i ω < r)
    {A : Set Ω} (ha : early X r V N ⊆ A) (ω : Ω) (hw : ∀ i, |X i ω| ≤ K) :
    |∑ i ∈ Finset.range N, panel X r i (ongoing V i) ω| ≤
      K^3*(V ω:ℝ)+2*K*(r+K)^2+r^3*A.indicator (1 : Ω → ℝ) ω := by
  have hh : 0 ≤ A.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ => zero_le_one) _
  have hk := (abs_nonneg _).trans (hw 0)
  have he := edge_potential hr hw (hs ω) _ hh (fun h => indicator_of_mem (ha ⟨hn ω,h⟩) _)
  have hb := (at_edge hr hw (hs ω)).1
  have hp := cubic_sum hr (V ω) ω hw
  have he' : (∑ i ∈ Finset.range N, panel X r i (ongoing V i) ω) =
      ∑ i ∈ Finset.range (V ω), coupon r (draw X i ω) (X i ω) :=
    until_sum (fun i y => coupon r (draw X i y) (X i y)) hn ω
  rw [he']
  obtain ⟨h1,h2⟩ := abs_le.mp he
  obtain ⟨h3,h4⟩ := abs_le.mp hp
  have hy := mul_le_mul_of_nonneg_left hb (show 0 ≤ K*(r+K) by positivity)
  exact abs_le.mpr ⟨by linarith only [hy,h1,h4],by linarith only [hy,h2,h3]⟩

def area (μ : Measure Ω) (X : ℕ → Ω → ℝ) (V : Ω → ℕ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, ∫ ω in ongoing V i, draw X i ω ∂μ

variable [IsProbabilityMeasure μ]

theorem Online.draw_area (H : Online μ ℱ X K v) (hv : Rule ℱ V)
    (hr : 0 < r) (hn : ∀ ω, V ω ≤ N) (hs : ∀ ω, ∀ i < V ω, span X i ω < r) :
    |v*(3*area μ X V N - r*fee μ V)| ≤
      K^3*fee μ V+2*K*(r+K)^2+r^3*μ.real (early X r V N) := by
  let A := toMeasurable μ (early X r V N)
  have ha : MeasurableSet A := measurableSet_toMeasurable μ _
  let F := fun i => panel X r i (ongoing V i)
  have hi (i : ℕ) := H.panel_mean (hv.ongoing_seen i) hr (fun ω hw => hs ω i hw)
  have hm (i : ℕ) (_ : i ∈ Finset.range N) : Integrable (F i) μ := (hi i).1
  have hj := integrable_finset_sum _ hm
  have he : (∫ ω, ∑ i ∈ Finset.range N, F i ω ∂μ) =
      v*(3*area μ X V N - r*fee μ V) := by
    rw [integral_finset_sum _ hm,← hv.sum_time hn]
    unfold area
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hi i).2
  let G := fun ω => K^3*(V ω:ℝ)+2*K*(r+K)^2
  let J := A.indicator (1 : Ω → ℝ)
  have hu := hv.count_int (μ := μ) hn
  have hg : Integrable G μ := (hu.const_mul _).add (integrable_const _)
  have hj' : Integrable J μ := (integrable_const (1:ℝ)).indicator ha
  rw [← he]
  apply (abs_integral_le_integral_abs ..).trans
  refine (integral_mono_ae hj.abs (hg.add (hj'.const_mul (r^3))) ?_).trans_eq ?_
  · filter_upwards [H.toClock.ae_bound] with ω hw
    exact coupon_bound hr hn hs (subset_toMeasurable μ _) ω hw
  rw [integral_add' hg (hj'.const_mul _)]
  unfold G J
  rw [integral_add (hu.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_indicator_one ha]
  simp [A,fee,measureReal_def]

assert_kernel_only Online.draw_area

end TetraStereo.Engine.RingSaddle.Depth
