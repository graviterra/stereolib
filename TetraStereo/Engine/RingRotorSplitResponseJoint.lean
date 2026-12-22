import TetraStereo.Engine.RingRotorSplitResponseCoupled

/-!
# Joint transfer of heights, slopes and gains on a single coupling event

Local uniform approximation is needed only at interpolation nodes.
The set of fixed levels is countable. All compact intervals and all
positive gain factors are allowed simultaneously.
-/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle
open Response Response.Clock Extrema

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {a v : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}

theorem Response.Clock.tracks_of_interpolation {f : ℝ → ℝ} {x : ℕ → ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} (hv : 0 < v) (hl : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hu : ∀ n (i : ℕ), u n ((i:ℝ)*v / L n ^ 2) = SplitExit.walk (x n) i / L n)
    (ht : ∀ T ≥ 0, TendstoUniformlyOn u f atTop (Icc 0 T)) :
    Tracks f (fun n => SplitExit.walk (x n)) L v := by
  refine ⟨hv,hl,hp,fun _ => by simp [SplitExit.walk,SplitExit.word],?_⟩
  intro T ht' ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht T ht') ε he] with n hn
  intro i hi
  have hl' := hp n
  have hm := hn _ ⟨show 0 ≤ (i:ℝ)/rate (L n) v by unfold rate; positivity,hi⟩
  rw [dist_comm,Real.dist_eq,rate,div_div_eq_mul_div,hu] at hm
  rwa [rate,div_div_eq_mul_div]

namespace Wiener

/-- The height, its log-scale derivative and the gain refer to the same
triangular array, damping, initial normalization and horizon. -/
theorem Process.joint_response (H : Process μ ℱ B) (ha : 0 ≤ a)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    {ι : Type*} [Countable ι] (C : ι → ℝ) (hc : ∀ i, 0 < C i) :
    ∀ᵐ ω ∂μ,
      (∀ b d : ℝ, 0 < b → b ≤ d →
        TendstoUniformlyOn (fun n c => log (SplitExit.record a (c * L n) (X n ω) (N n)) / 2 / L n)
          (Extrema.high (track B ω)) atTop (Icc b d) ∧
        Tendsto (fun n => ∫ c in b..d,
          |SplitExit.marginal a (c * L n) (X n ω) (N n) - mark (track B ω) c|)
          atTop (𝓝 0)) ∧
      ∀ i, Tendsto (fun n => SplitExit.marginal a (C i * L n) (X n ω) (N n))
        atTop (𝓝 (mark (track B ω) (C i))) ∧
      ∀ k > 0, Tendsto (fun n => SplitExit.record a (C i * L n + log k) (X n ω) (N n) /
        SplitExit.record a (C i * L n) (X n ω) (N n))
          atTop (𝓝 (1 + (k^2-1) * mark (track B ω) (C i))) := by
  filter_upwards [H.path,hx,ae_all_iff.mpr (fun i => H.no_delay (hc i))] with ω hf h hd
  constructor
  · intro b d hb hbd
    have he := h.curves hf ha hn hp hb hbd
    simp only [← as_record,fun n s => marginal_eq (x := X n ω) (s := s) ha (hp n)]
    exact he
  · intro i
    obtain ⟨p,q,hw⟩ := window_exists hf (hc i) (hd i)
    exact h.fixed hf ha (hc i) hn hw

assert_kernel_only Process.joint_response
assert_kernel_only tracks_of_interpolation
end Wiener
end TetraStereo.Engine.RingSaddle
