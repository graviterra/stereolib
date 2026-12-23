import TetraStereo.Engine.RingRotorSplitPowerShifts
import TetraStereo.Engine.RingRotorSplitMatrixRecover
import TetraStereo.Engine.RingRotorSplitMatrixStream

/-! # Summability of laboratory coordinate costs in the rotating experiment -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J

open MeasureTheory ProbabilityTheory Power GaussianBound


variable {κ : ℝ} {s : ℕ → ℝ} (hk : 0 < κ) (hu : κ ≤ 2) (hs : ∀ n, 0 ≤ s n)
include hk hu hs

omit J hs in
lemma cost_le_power {z : ℝ} (hz : 0 ≤ z) (t : ℝ) :
    cost κ z t ≤ |t| ^ κ := by
  by_cases ht : t = 0
  · simp [ht,cost,Real.zero_rpow hk.ne']
  have hp := abs_pos.mpr ht
  rw [cost]
  refine (div_le_div_of_nonneg_left (sq_nonneg t) (Real.rpow_pos_of_pos hp (2-κ))
    (Real.rpow_le_rpow hp.le (le_add_of_nonneg_left hz) (sub_nonneg.mpr hu))).trans_eq ?_
  rw [div_eq_iff (Real.rpow_pos_of_pos hp _).ne',← Real.rpow_add hp]
  simp

theorem fast_cost {x : Plane} (hx : L x = 0) (i : Fin 2) :
    Summable (fun n => cost κ (s (n+1)) (S.T (n+1) x i)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between H.contract
  obtain ⟨b,hb,h⟩ := H.fast J.ne J.slow (by simpa only [hx] using J.limit x) hr hr'
  have hr₀ := H.positive.trans hr
  have hα := H.friction
  have hσ := H.amplitude
  have hg := (summable_geometric_of_lt_one (Real.rpow_nonneg hr₀.le κ)
    (Real.rpow_lt_one hr₀.le hr' hk)).mul_left (((1+α)/σ*b)^κ)
  refine Summable.of_nonneg_of_le (fun _ => cost_nonneg (hs _) _ _) (fun n => ?_) hg
  have ht : |S.T (n+1) x i| ≤ (1+α)/σ*b*r^n := by
    rw [← Real.norm_eq_abs,mul_assoc]
    exact (PiLp.norm_apply_le _ _).trans ((H.exposure_bound n x).trans
      (mul_le_mul_of_nonneg_left (h n) (by positivity)))
  refine (cost_le_power hk hu (hs _) _).trans
    ((Real.rpow_le_rpow (abs_nonneg _) ht hk.le).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hr₀.le,
    ← Real.rpow_mul_natCast hr₀.le,mul_comm (n:ℝ)]

theorem row_cost {x : Plane}
    (hx : L x = 0 ∨ Summable (fun n => cost κ (s (n+1)) (signal S a n))) (i : Fin 2) :
    Summable (fun n => cost κ (s (n+1)) (S.T (n+1) x i)) := by
  rcases hx with hx|ha
  · exact J.fast_cost hk hu hs hx i
  have hf := J.fast_cost hk hu hs (x := x - L x • a) (by simp [J.unit]) i
  refine Summable.of_nonneg_of_le (fun _ => cost_nonneg (hs _) _ _) (fun n => ?_)
    ((hf.add (ha.mul_left ((max 1 |L x|)^2))).mul_left 4)
  have hm : cost κ (s (n+1)) (S.T (n+1) a i) ≤ cost κ (s (n+1)) (signal S a n) :=
    cost_mono hk.le hu (hs _) (by rw [magnitude]; exact S.pivot_max a n i)
  have he := (scalar_bound hk.le hu (hs (n+1)) (L x) (S.T (n+1) a i)).trans
    (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hp := plus_bound hk.le hu (hs (n+1)) (S.T (n+1) (x - L x • a) i)
    (L x * S.T (n+1) a i)
  refine le_trans (le_of_eq ?_) (hp.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num)))
  simp

assert_kernel_only fast_cost
assert_kernel_only row_cost
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
