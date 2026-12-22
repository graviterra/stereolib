import TetraStereo.Engine.RingRotorSplitResponseGain
import TetraStereo.Engine.RingRotorSplitResponseDelay

/-!
# Molecular response on a coupled probability space

The same event treats any chosen countable set of levels and every
positive fixed amplitude divisor. The locally uniform coupling of the
clock to the given Brownian process is an input.
-/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle
open Response Response.Clock Extrema

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c a v k : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}

def SplitExit.marginal (a s : ℝ) (x : ℕ → ℝ) (N : Option ℕ) :=
  deriv (fun z => log (SplitExit.record a z x N) / 2) s

namespace Response.Clock
variable {f : ℝ → ℝ} {x : ℕ → ℕ → ℝ} {p q : ℝ}

theorem marginal_eq {s : ℝ} {x : ℕ → ℝ} {N : Option ℕ}
    (ha : 0 ≤ a) (hp : Covers 1 N) :
    SplitExit.marginal a s x N =
      Bridge.Scale.response (read a (SplitExit.walk x) N) (exp (2*s)) := by
  unfold SplitExit.marginal
  simp_rw [← as_record]
  exact ((read_shape _ _ _).log_deriv _ (positive ha
    (show SplitExit.walk x 0 = 0 by simp [SplitExit.walk,SplitExit.word]) hp (exp_pos _))).deriv

theorem Tracks.fixed (h : Tracks f (fun n => SplitExit.walk (x n)) L v)
    (hf : Extrema.Path f) (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v)
    (hw : Window f p c q) :
    Tendsto (fun n => SplitExit.marginal a (c * L n) (x n) (N n))
      atTop (𝓝 (mark f c)) ∧
    ∀ k > 0, Tendsto (fun n => SplitExit.record a (c * L n + log k) (x n) (N n) /
      SplitExit.record a (c * L n) (x n) (N n)) atTop (𝓝 (1 + (k^2-1) * mark f c)) := by
  let J := fun n => read a (SplitExit.walk (x n)) (N n)
  have hp : ∀ᶠ n in atTop, Covers 1 (N n) := by
    simpa [lengthAt] using hn 0 le_rfl
  constructor
  · have hs : ∀ᶠ n in atTop, Bridge.Scale.Shape (J n) ∧ 0 < Clock.base L c n ∧
        0 < J n (Clock.base L c n) :=
      hp.mono fun n h₁ => ⟨read_shape _ _ _,exp_pos _,positive ha (h.start n) h₁ (exp_pos _)⟩
    have hg := h.gain hf ha hc hn hw (by norm_num : (0:ℝ) < 4)
    suffices Tendsto (fun n => Bridge.Scale.response (J n) (Clock.base L c n))
        atTop (𝓝 (mark f c)) from
      this.congr' (hp.mono fun n h₁ => (marginal_eq ha h₁).symm)
    rcases mark_cases f c with hm|hm
    · rw [hm]
      rw [hm,mul_zero,add_zero] at hg
      exact Bridge.Scale.slope_zero (by norm_num : (1:ℝ) < 4) hs hg
    · rw [hm]
      rw [hm,mul_one,show (1:ℝ)+(4-1)=4 by norm_num] at hg
      exact Bridge.Scale.slope_one (by norm_num : (1:ℝ) < 4) hs hg
  · intro k hk
    apply (h.gain hf ha hc hn hw (sq_pos_of_pos hk)).congr'
    filter_upwards with n
    rw [← as_record,← as_record,Clock.base, mul_add,exp_add,
      two_mul (log k),exp_add,exp_log hk,← sq,mul_comm (k^2)]

end Response.Clock
namespace Wiener

theorem Process.gain_limit (H : Process μ ℱ B) (ha : 0 ≤ a) (hc : 0 < c)
    (hn : Long N L v) (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hk : 0 < k) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => SplitExit.record a (c * L n + log k) (X n ω) (N n) /
      SplitExit.record a (c * L n) (X n ω) (N n)) atTop (𝓝 (1 + (k^2-1) * mark (track B ω) c)) := by
  filter_upwards [H.path,H.no_delay hc,hx] with ω hf hd h
  obtain ⟨p,q,hw⟩ := window_exists hf hc hd
  exact (h.fixed hf ha hc hn hw).2 k hk

assert_kernel_only Process.gain_limit
end Wiener
end TetraStereo.Engine.RingSaddle
