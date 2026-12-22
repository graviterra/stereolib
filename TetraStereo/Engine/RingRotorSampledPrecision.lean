import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorSampledOU
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite ceiling for velocity information in sampled free Langevin dynamics

For equal known initial position, minimize the squared standardized Gaussian
shift while forcing the two position records to agree. An initial velocity
difference d and next velocity difference y incur a velocity cost and a bridge
cost. Dynamic programming minimizes the sum with the remaining cost. This
file proves the minimum recurrence and its limit. The interpretation via
finite Gaussian testing and passage to infinite testing are paper arguments.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace TetraStereo.Engine.RingSaddle.Sampled

/-- The squared-distance coefficient plus one. -/
def shiftedInfo (u z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (u * shiftedInfo u z n + z ^ 2) / (u + shiftedInfo u z n)

private theorem step_bounds {u z x : ℝ} (hz : 1 ≤ z) (hu : z ≤ u)
    (hx : 1 ≤ x) (hxz : x ≤ z) :
    x ≤ (u * x + z ^ 2) / (u + x) ∧ (u * x + z ^ 2) / (u + x) ≤ z := by
  have hp : 0 < u + x := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxz) (show 0 ≤ z + x by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hu)]

private theorem info_bounds {u z : ℝ} (hz : 1 ≤ z) (hu : z ≤ u) (n : ℕ) :
    1 ≤ shiftedInfo u z n ∧ shiftedInfo u z n ≤ z := by
  induction n with
  | zero => exact ⟨le_rfl, hz⟩
  | succ n ih =>
    have hs := step_bounds hz hu ih.1 ih.2
    exact ⟨ih.1.trans hs.1, hs.2⟩

/-- The positive fixed point is the limit at arbitrarily long horizons. -/
theorem shiftedInfo_limit {u z : ℝ} (hz : 1 ≤ z) (hu : z ≤ u) :
    Tendsto (shiftedInfo u z) atTop (𝓝 z) := by
  have mono : Monotone (shiftedInfo u z) := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨h₁,h₂⟩ := info_bounds hz hu n
    exact (step_bounds hz hu h₁ h₂).1
  have hb : BddAbove (range (shiftedInfo u z)) := by
    refine ⟨z, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (info_bounds hz hu n).2
  let L := ⨆ n, shiftedInfo u z n
  have ht : Tendsto (shiftedInfo u z) atTop (𝓝 L) := tendsto_atTop_ciSup mono hb
  have hL : 1 ≤ L := le_ciSup hb 0
  have hp : 0 < u + L := by linarith
  have ht' : Tendsto (fun n => shiftedInfo u z (n+1)) atTop
      (𝓝 ((u * L + z ^ 2) / (u + L))) :=
    ((ht.const_mul u).add_const (z ^ 2)).div (ht.const_add u) hp.ne'
  have h := tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1)) ht'
  have he := (eq_div_iff hp.ne').mp h
  have hLz : L = z := by
    have hs : L ^ 2 = z ^ 2 := by linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by linarith)
  rwa [hLz] at ht

/-- Completion of the square for one velocity change followed by a remaining
quadratic cost. -/
theorem action_minimum {u z k : ℝ} (hz : 1 ≤ z) (hu : z ≤ u)
    (hk : u ^ 2 - k ^ 2 = z ^ 2) (n : ℕ) (d : ℝ) :
    IsLeast (range (fun y : ℝ => (u - 1) * d ^ 2 - 2 * k * d * y +
      (u + shiftedInfo u z n) * y ^ 2))
      ((shiftedInfo u z (n+1) - 1) * d ^ 2) := by
  have hp : 0 < u + shiftedInfo u z n := by linarith [(info_bounds hz hu n).1]
  have hid (y : ℝ) :
      (u - 1) * d ^ 2 - 2 * k * d * y + (u + shiftedInfo u z n) * y ^ 2 =
      (shiftedInfo u z (n+1) - 1) * d ^ 2 +
      (u + shiftedInfo u z n) * (y - k * d / (u + shiftedInfo u z n)) ^ 2 := by
    rw [shiftedInfo, ← hk]
    field_simp
    ring
  constructor
  · refine ⟨k * d / (u + shiftedInfo u z n), ?_⟩
    dsimp only
    rw [hid, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hid]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))

/-- Square root of the ratio between the time lag and the bridge variance. -/
def ceilingRoot (t : ℝ) := Real.sqrt (t / (t - 2 * shear t))

def costDiag (t : ℝ) := (1 / shear t + shear t * ceilingRoot t ^ 2) / 2
def costOff (t : ℝ) := (1 / shear t - shear t * ceilingRoot t ^ 2) / 2

private theorem shear_pos {t : ℝ} (ht : 0 < t) : 0 < shear t :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) (by positivity)

private theorem ceilingRoot_sq {t : ℝ} (ht : 0 < t) :
    ceilingRoot t ^ 2 = t / (t - 2 * shear t) :=
  Real.sq_sqrt (div_pos ht (bridge_variance_pos ht)).le

private theorem coefficients {t : ℝ} (ht : 0 < t) :
    1 ≤ ceilingRoot t ∧ ceilingRoot t ≤ costDiag t ∧
      costDiag t ^ 2 - costOff t ^ 2 = ceilingRoot t ^ 2 := by
  have hc := shear_pos ht
  have he : costDiag t ^ 2 - costOff t ^ 2 = ceilingRoot t ^ 2 := by
    unfold costDiag costOff
    field_simp
    ring
  have hr : 1 ≤ ceilingRoot t := by
    have h : 1 < t / (t - 2 * shear t) := (one_lt_div (bridge_variance_pos ht)).mpr (by linarith)
    have hp : 0 ≤ ceilingRoot t := Real.sqrt_nonneg _
    exact (sq_le_sq₀ zero_le_one hp).mp (by linarith [ceilingRoot_sq ht])
  have hu : 0 < costDiag t := by unfold costDiag; positivity
  exact ⟨hr, (sq_le_sq₀ (zero_le_one.trans hr) hu.le).mp
    (by linarith [sq_nonneg (costOff t)]), he⟩

/-- Squared standardized shift for the velocity endpoint and the independent
position bridge, with identical observed positions at both ends. -/
def stepCost (t d y : ℝ) :=
  (y - Real.exp (-t) * d) ^ 2 / ((1 - Real.exp (-t) ^ 2) / 2) +
    (shear t * (d + y)) ^ 2 / (t - 2 * shear t)

private theorem velocity_cost {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d y : ℝ) :
    (y - a * d) ^ 2 / ((1 - a ^ 2) / 2) =
      (1 / ((1 - a) / (1 + a))) * (d - y) ^ 2 / 2 +
      ((1 - a) / (1 + a)) * (d + y) ^ 2 / 2 + y ^ 2 - d ^ 2 := by
  have hp : 0 < 1 - a := sub_pos.mpr ha'
  have hd : 0 < 1 - a ^ 2 := sub_pos.mpr (pow_lt_one₀ ha.le ha' (by decide))
  field_simp
  ring

private theorem stepCost_eq {t : ℝ} (ht : 0 < t) (d y : ℝ) :
    stepCost t d y = (costDiag t - 1) * d ^ 2 - 2 * costOff t * d * y +
      (costDiag t + 1) * y ^ 2 := by
  have hb := bridge_variance_pos ht
  have hq : t / (t - 2 * shear t) = 1 + (2 * shear t) / (t - 2 * shear t) := by
    rw [div_eq_iff hb.ne', add_mul, div_mul_cancel₀ _ hb.ne']
    ring
  have hv : (y - Real.exp (-t) * d) ^ 2 / ((1 - Real.exp (-t) ^ 2) / 2) =
      (1 / shear t) * (d - y) ^ 2 / 2 +
      shear t * (d + y) ^ 2 / 2 + y ^ 2 - d ^ 2 :=
    velocity_cost (Real.exp_pos (-t)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) d y
  rw [stepCost, hv, costDiag, costOff, ceilingRoot_sq ht, hq]
  ring

/-- Coefficient of the minimum total cost as a function of launch velocity
difference, for a known launch position and n observed positions. -/
def velocityInfo (t : ℝ) (n : ℕ) := shiftedInfo (costDiag t) (ceilingRoot t) n - 1

theorem velocityInfo_zero (t : ℝ) : velocityInfo t 0 = 0 := by
  simp [velocityInfo, shiftedInfo]

theorem velocityInfo_minimum {t : ℝ} (ht : 0 < t) (n : ℕ) (d : ℝ) :
    IsLeast (range (fun y => stepCost t d y + velocityInfo t n * y ^ 2))
      (velocityInfo t (n+1) * d ^ 2) := by
  obtain ⟨hz,hu,hk⟩ := coefficients ht
  have he : (fun y => stepCost t d y + velocityInfo t n * y ^ 2) =
      (fun y => (costDiag t - 1) * d ^ 2 - 2 * costOff t * d * y +
        (costDiag t + shiftedInfo (costDiag t) (ceilingRoot t) n) * y ^ 2) := by
    funext y
    rw [stepCost_eq ht, velocityInfo]
    ring
  rw [he]
  exact action_minimum hz hu hk n d

theorem velocityInfo_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (velocityInfo t) atTop (𝓝 (Real.sqrt (t / (t - 2 * shear t)) - 1)) := by
  obtain ⟨hz,hu,_⟩ := coefficients ht
  exact (shiftedInfo_limit hz hu).sub_const 1

assert_kernel_only shiftedInfo_limit
assert_kernel_only action_minimum
assert_kernel_only velocityInfo_zero
assert_kernel_only velocityInfo_minimum
assert_kernel_only velocityInfo_limit

end TetraStereo.Engine.RingSaddle.Sampled
