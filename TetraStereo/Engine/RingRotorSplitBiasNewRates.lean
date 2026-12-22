import TetraStereo.Engine.RingRotorSplitBiasNewMinimum

/-! # Shift of exponential rates at the ultimate minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

def tiltedMeans {ι : Type*} (a : ι → ℝ) (t : ℝ) (i : ι) :=
  a i / (1+t*a i)

theorem tiltedMeans_sum {ι : Type*} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (h : Summable a) (ht : 0 < t) :
    Summable (tiltedMeans a t) := by
  apply Summable.of_nonneg_of_le _ _ h
  · intro i
    unfold tiltedMeans
    have := ha i
    positivity
  · exact fun i => div_le_self (ha i) (le_add_of_nonneg_right (mul_nonneg ht.le (ha i)))

theorem lap_quotient {ι : Type*} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (h : Summable a) (hs : 0 < s) (ht : 0 < t) :
    lap a (s+t) / lap a t = lap (tiltedMeans a t) s := by
  rw [lap,lap,lap,← exp_sub,show -exponent a (s+t) - -exponent a t =
    -(exponent a (s+t) - exponent a t) by ring]
  congr 2
  unfold exponent
  rw [← (log_sum ha h (add_pos hs ht)).tsum_sub (log_sum ha h ht)]
  apply tsum_congr
  intro i
  have := ha i
  rw [← log_div (by positivity) (by positivity),tiltedMeans]
  congr 1
  field_simp
  ring

/-- Modes indexed by a genuine turn and k = 0,1,... . The k = 0
term vanishes. Positive indices have the reciprocal rates below. -/
def minimumMeans (x : ℝ) (ω : BrownianPath) :=
  tiltedMeans (modes (fun r : switches ω => (r : ℝ))) (x^2/2)

theorem minimumMeans_zero (x : ℝ) (ω : BrownianPath) (r : switches ω) :
    minimumMeans x ω (r,0) = 0 := by
  simp [minimumMeans,tiltedMeans,modes,unitMode]

theorem minimumMeans_rate (x : ℝ) (ω : BrownianPath) (r : switches ω)
    (k : ℕ) (hk : 0 < k) :
    minimumMeans x ω (r,k) = 1 / ((x^2 + π^2 * (k:ℝ)^2/(r:ℝ)^2)/2) := by
  have hr : 0 < (r:ℝ) := r.property.1
  simp only [minimumMeans,tiltedMeans,modes,unitMode]
  field_simp
  ring

theorem Process.minimum_modes (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    ∀ᵐ ω ∂P.law x, Summable (minimumMeans x ω) ∧
      (P.law x)[fun w => exp (-(s*minimumTime w)) | entireCurve] ω =
        lap (minimumMeans x ω) s := by
  filter_upwards [P.minimum_laplace hx hs,P.full_square hx] with ω hw hi
  have h := (modes_sum hi.hasSum).summable
  have ht : 0 < x^2/2 := by positivity
  refine ⟨tiltedMeans_sum (modes_pos _) h ht,?_⟩
  rw [hw,switchLap,switchLap,sq_sqrt (by positivity),
    show (x^2+2*s)/2 = s+x^2/2 by ring]
  exact lap_quotient (modes_pos _) h hs ht

assert_kernel_only minimumMeans_rate
assert_kernel_only Process.minimum_modes
end TetraStereo.Engine.RingSaddle.Wiener
