import TetraStereo.KernelOnly
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite spectral response of a launch experiment

Here s is the logarithm of inverse displacement amplitude. The inputs are
positive eigenvalues of the velocity covariance and the squared coordinates
of the mean derivative. The results start after diagonalization.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral

def noise (s : ℝ) := Real.exp (-2 * s)
def fraction (l s : ℝ) := noise s / (l + noise s)
def mass (l w s : ℝ) := w / (l + noise s)

theorem noise_pos (s : ℝ) : 0 < noise s := Real.exp_pos _

theorem noise_deriv (s : ℝ) : HasDerivAt noise (-2 * noise s) s := by
  unfold noise
  exact ((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.congr_deriv (by ring)

theorem fraction_deriv {l : ℝ} (hl : 0 < l) (s : ℝ) :
    HasDerivAt (fraction l) (-2 * fraction l s * (1 - fraction l s)) s := by
  have h := add_pos hl (noise_pos s)
  refine ((noise_deriv s).fun_div ((noise_deriv s).const_add l) h.ne').congr_deriv ?_
  unfold fraction
  field_simp
  ring

theorem mass_deriv {l : ℝ} (hl : 0 < l) (w s : ℝ) :
    HasDerivAt (mass l w) (2 * (mass l w s * fraction l s)) s := by
  have h := add_pos hl (noise_pos s)
  refine ((hasDerivAt_const s w).fun_div ((noise_deriv s).const_add l) h.ne').congr_deriv ?_
  unfold mass fraction
  field_simp
  ring

assert_kernel_only fraction_deriv
assert_kernel_only mass_deriv


/-- Nontrivial finite spectral experiment. The signed load is the component
of the derivative of the mean in the indicated eigendirection. -/
structure Experiment (ι : Type*) where
  eig : ι → ℝ
  load : ι → ℝ
  eig_pos : ∀ i, 0 < eig i
  visible : ∃ i, load i ≠ 0

namespace Experiment
variable {ι : Type*} [Fintype ι] (E : Experiment ι)

def m (i : ι) := mass (E.eig i) (E.load i ^ 2)
def p (i : ι) := fraction (E.eig i)
def info (s : ℝ) := ∑ i, E.m i s
def first (s : ℝ) := ∑ i, E.m i s * E.p i s
def second (s : ℝ) := ∑ i, E.m i s * E.p i s ^ 2
def response (s : ℝ) := E.first s / E.info s
def rate (s : ℝ) := 4 * (E.second s / E.info s) - 2 * E.response s - 2 * E.response s ^ 2

omit [Fintype ι] in
theorem m_nonneg (i : ι) (s : ℝ) : 0 ≤ E.m i s :=
  div_nonneg (sq_nonneg _) (add_pos (E.eig_pos i) (noise_pos s)).le

theorem info_pos (s : ℝ) : 0 < E.info s := by
  obtain ⟨j, hj⟩ := E.visible
  exact Finset.sum_pos' (fun i _ => E.m_nonneg i s)
    ⟨j, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hj) (add_pos (E.eig_pos j) (noise_pos s))⟩

omit [Fintype ι] in
theorem p_nonneg (i : ι) (s : ℝ) : 0 ≤ E.p i s :=
  (div_pos (noise_pos s) (add_pos (E.eig_pos i) (noise_pos s))).le

omit [Fintype ι] in
theorem p_le (i : ι) (s : ℝ) : E.p i s ≤ 1 :=
  (div_le_one (add_pos (E.eig_pos i) (noise_pos s))).mpr
    (le_add_of_nonneg_left (E.eig_pos i).le)

theorem response_bounds (s : ℝ) : 0 ≤ E.response s ∧ E.response s ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (E.m_nonneg i s) (E.p_nonneg i s)) (E.info_pos s).le, ?_⟩
  apply (div_le_one (E.info_pos s)).mpr
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (E.m_nonneg i s) (E.p_le i s)

theorem info_deriv (s : ℝ) : HasDerivAt E.info (2 * E.first s) s := by
  unfold info first
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => mass_deriv (E.eig_pos i) _ s)

theorem log_info_deriv (s : ℝ) :
    HasDerivAt (fun x => Real.log (E.info x) / 2) (E.response s) s := by
  refine (((E.info_deriv s).log (E.info_pos s).ne').div_const 2).congr_deriv ?_
  unfold response
  ring

theorem first_deriv (s : ℝ) :
    HasDerivAt E.first (4 * E.second s - 2 * E.first s) s := by
  unfold first second
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have hm : HasDerivAt (E.m i) (2 * (E.m i s * E.p i s)) s :=
    mass_deriv (E.eig_pos i) _ s
  have hp : HasDerivAt (E.p i) (-2 * E.p i s * (1 - E.p i s)) s :=
    fraction_deriv (E.eig_pos i) s
  exact (hm.mul hp).congr_deriv (by ring)

theorem response_deriv (s : ℝ) : HasDerivAt E.response (E.rate s) s := by
  have h := E.info_pos s
  refine ((E.first_deriv s).fun_div (E.info_deriv s) h.ne').congr_deriv ?_
  unfold rate response
  field_simp

theorem variance_identity (s : ℝ) :
    (∑ i, E.m i s * (E.p i s - E.response s) ^ 2) =
      E.second s - E.info s * E.response s ^ 2 := by
  calc
    _ = ∑ i, (E.m i s * E.p i s ^ 2 - 2 * E.response s * (E.m i s * E.p i s) +
        E.m i s * E.response s ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = E.second s - 2 * E.response s * E.first s + E.info s * E.response s ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    _ = _ := by
      have h := E.info_pos s
      unfold response
      field_simp
      ring

/-- The two sharp speed bounds on the derivative of the actual response. -/
theorem speed (s : ℝ) :
    -2 * E.response s * (1 - E.response s) ≤ deriv E.response s ∧
    deriv E.response s ≤ 2 * E.response s * (1 - E.response s) := by
  have vlo : 0 ≤ E.second s - E.info s * E.response s ^ 2 := by
    rw [← E.variance_identity]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (E.m_nonneg i s) (sq_nonneg _)
  have lo : E.response s ^ 2 ≤ E.second s / E.info s := by
    rw [le_div_iff₀ (E.info_pos s), mul_comm]
    exact sub_nonneg.mp vlo
  have hi : E.second s / E.info s ≤ E.response s := by
    apply div_le_div_of_nonneg_right _ (E.info_pos s).le
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (E.m_nonneg i s))
    rw [sq]
    exact mul_le_of_le_one_right (E.p_nonneg i s) (E.p_le i s)
  rw [(E.response_deriv s).deriv, rate]
  constructor <;> linarith only [lo, hi]

assert_kernel_only info_deriv
assert_kernel_only log_info_deriv
assert_kernel_only response_bounds
assert_kernel_only response_deriv
assert_kernel_only variance_identity
assert_kernel_only speed
end Experiment

namespace Experiment
variable {ι : Type*} [Fintype ι] (E : Experiment ι)

theorem strict_bounds (s : ℝ) : 0 < E.response s ∧ E.response s < 1 := by
  obtain ⟨j, hj⟩ := E.visible
  have hm : 0 < E.m j s :=
    div_pos (sq_pos_of_ne_zero hj) (add_pos (E.eig_pos j) (noise_pos s))
  have hp : 0 < E.p j s := div_pos (noise_pos s) (add_pos (E.eig_pos j) (noise_pos s))
  have hp' : E.p j s < 1 := (div_lt_one (add_pos (E.eig_pos j) (noise_pos s))).mpr
    (lt_add_of_pos_left _ (E.eig_pos j))
  constructor
  · exact div_pos (Finset.sum_pos' (fun i _ => mul_nonneg (E.m_nonneg i s) (E.p_nonneg i s))
      ⟨j, Finset.mem_univ _, mul_pos hm hp⟩) (E.info_pos s)
  · apply (div_lt_one (E.info_pos s)).mpr
    exact Finset.sum_lt_sum
      (fun i _ => mul_le_of_le_one_right (E.m_nonneg i s) (E.p_le i s))
      ⟨j, Finset.mem_univ _, mul_lt_of_lt_one_right hm hp'⟩

def logOdds (s : ℝ) := Real.log (E.response s) - Real.log (1 - E.response s)

theorem logOdds_deriv (s : ℝ) :
    HasDerivAt E.logOdds (deriv E.response s / (E.response s * (1 - E.response s))) s := by
  obtain ⟨h, h'⟩ := E.strict_bounds s
  have g := sub_pos.mpr h'
  have hc := (E.response_deriv s).differentiableAt.hasDerivAt
  refine ((hc.log h.ne').sub ((hc.const_sub 1).log g.ne')).congr_deriv ?_
  field_simp
  ring

theorem logOdds_speed (s : ℝ) : |deriv E.logOdds s| ≤ 2 := by
  obtain ⟨h, h'⟩ := E.strict_bounds s
  have hden := mul_pos h (sub_pos.mpr h')
  rw [(E.logOdds_deriv s).deriv, abs_le, le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨by simpa only [mul_assoc] using (E.speed s).1,
    by simpa only [mul_assoc] using (E.speed s).2⟩

theorem logOdds_distance {s t : ℝ} (hst : s < t) :
    |E.logOdds t - E.logOdds s| ≤ 2 * (t - s) := by
  have hf : Differentiable ℝ E.logOdds := fun x => (E.logOdds_deriv x).differentiableAt
  obtain ⟨x, _, hx⟩ :=
    exists_deriv_eq_slope E.logOdds hst hf.continuous.continuousOn hf.differentiableOn
  have h := E.logOdds_speed x
  rwa [hx, abs_div, abs_of_pos (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)] at h

/-- A passage in either direction must pay the full logistic width. -/
theorem width {s t d : ℝ} (hst : s < t) (hd : 0 < d) (hd' : d < 1)
    (h : (E.response s = d ∧ E.response t = 1 - d) ∨
         (E.response s = 1 - d ∧ E.response t = d)) :
    Real.log ((1 - d) / d) ≤ t - s := by
  have hb := abs_le.mp (E.logOdds_distance hst)
  rw [Real.log_div (sub_pos.mpr hd').ne' hd.ne']
  unfold logOdds at hb
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
    rw [ht, hs, sub_sub_cancel] at hb <;> linarith only [hb.1, hb.2]

assert_kernel_only strict_bounds
assert_kernel_only logOdds_deriv
assert_kernel_only logOdds_speed
assert_kernel_only logOdds_distance
assert_kernel_only width

end Experiment

def amplitude (s : ℝ) := Real.exp (-s)

theorem amplitude_sq (s : ℝ) : amplitude s ^ 2 = noise s := by
  unfold amplitude noise
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem amplitude_deriv (s : ℝ) : HasDerivAt amplitude (-amplitude s) s := by
  unfold amplitude
  exact (hasDerivAt_id' s).fun_neg.exp.congr_deriv (by ring)

namespace Experiment
variable {ι : Type*} [Fintype ι] (E : Experiment ι)

/-- The two coefficients of the standardized GLS error per eigendirection,
for independent unit Gaussian velocity and displacement innovations. -/
def scale (s : ℝ) := (Real.sqrt (E.info s))⁻¹
def channel (i : ι) (s : ℝ) := mass (E.eig i) (E.load i) s * E.scale s
def velocity (i : ι) (s : ℝ) := Real.sqrt (E.eig i) * E.channel i s
def displacement (i : ι) (s : ℝ) := amplitude s * E.channel i s

theorem scale_deriv (s : ℝ) : HasDerivAt E.scale (-E.response s * E.scale s) s := by
  have h := E.info_pos s
  have h' : 0 < Real.sqrt (E.info s) := by positivity
  refine (((E.info_deriv s).sqrt h.ne').inv h'.ne').congr_deriv ?_
  unfold response scale
  rw [Real.sq_sqrt h.le]
  ring

theorem channel_deriv (i : ι) (s : ℝ) :
    HasDerivAt (E.channel i) ((2 * E.p i s - E.response s) * E.channel i s) s := by
  refine ((mass_deriv (E.eig_pos i) (E.load i) s).mul (E.scale_deriv s)).congr_deriv ?_
  unfold channel p
  ring

theorem velocity_deriv (i : ι) (s : ℝ) :
    HasDerivAt (E.velocity i) ((2 * E.p i s - E.response s) * E.velocity i s) s := by
  refine ((E.channel_deriv i s).const_mul (Real.sqrt (E.eig i))).congr_deriv ?_
  unfold velocity
  ring

theorem displacement_deriv (i : ι) (s : ℝ) :
    HasDerivAt (E.displacement i)
      ((2 * E.p i s - E.response s - 1) * E.displacement i s) s := by
  refine ((amplitude_deriv s).mul (E.channel_deriv i s)).congr_deriv ?_
  unfold displacement
  ring

theorem energy (i : ι) (s : ℝ) :
    E.velocity i s ^ 2 + E.displacement i s ^ 2 = E.m i s / E.info s := by
  unfold velocity displacement
  rw [mul_pow, mul_pow, ← add_mul, Real.sq_sqrt (E.eig_pos i).le, amplitude_sq]
  unfold channel scale m mass
  rw [mul_pow, inv_pow, Real.sq_sqrt (E.info_pos s).le]
  have h := add_pos (E.eig_pos i) (noise_pos s)
  have h' := E.info_pos s
  field_simp

theorem displacement_energy (i : ι) (s : ℝ) :
    E.displacement i s ^ 2 = E.m i s * E.p i s / E.info s := by
  unfold displacement channel scale m mass p fraction
  rw [mul_pow, amplitude_sq, mul_pow, inv_pow, Real.sq_sqrt (E.info_pos s).le]
  ring

/-- The estimator has unit conditional variance. -/
theorem unit_norm (s : ℝ) :
    (∑ i, (E.velocity i s ^ 2 + E.displacement i s ^ 2)) = 1 := by
  simp_rw [E.energy]
  rw [← Finset.sum_div]
  exact div_self (E.info_pos s).ne'

/-- Information sensitivity is the share of standardized error variance
carried by the displacement innovations. -/
theorem displacement_share (s : ℝ) :
    (∑ i, E.displacement i s ^ 2) = E.response s := by
  simp_rw [E.displacement_energy]
  rw [← Finset.sum_div]
  rfl

/-- The squared speed of the coefficient vector on the unit sphere. This
is the density factor in the Gaussian zero-crossing formula, squared,
before division by π². -/
theorem score_speed (s : ℝ) :
    (∑ i, (deriv (E.velocity i) s ^ 2 + deriv (E.displacement i) s ^ 2)) =
      E.response s * (1 - E.response s) := by
  calc
    _ = ∑ i, ((1 - 2 * E.response s) * (E.m i s * E.p i s) +
        E.response s ^ 2 * E.m i s) / E.info s := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(E.velocity_deriv i s).deriv, (E.displacement_deriv i s).deriv]
      let a := 2 * E.p i s - E.response s
      calc
        _ = a ^ 2 * (E.velocity i s ^ 2 + E.displacement i s ^ 2) +
            (1 - 2 * a) * E.displacement i s ^ 2 := by unfold a; ring
        _ = _ := by rw [E.energy, E.displacement_energy]; unfold a; ring
    _ = ((1 - 2 * E.response s) * E.first s + E.response s ^ 2 * E.info s) /
        E.info s := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    _ = _ := by
      have h := E.info_pos s
      unfold response
      field_simp
      ring

/-- Conditional covariance under common random numbers. -/
def covariance (s t : ℝ) := ∑ i, (E.velocity i s * E.velocity i t +
    E.displacement i s * E.displacement i t)

private theorem cross_term (i : ι) (s t : ℝ) :
    E.velocity i s * E.velocity i t + E.displacement i s * E.displacement i t =
      (amplitude s * E.m i s + amplitude t * E.m i t) /
        (amplitude s + amplitude t) * (E.scale s * E.scale t) := by
  calc
    _ = (Real.sqrt (E.eig i) ^ 2 + amplitude s * amplitude t) *
        (E.channel i s * E.channel i t) := by unfold velocity displacement; ring
    _ = _ := by
      rw [Real.sq_sqrt (E.eig_pos i).le]
      have hs := add_pos (E.eig_pos i) (noise_pos s)
      have ht := add_pos (E.eig_pos i) (noise_pos t)
      have h : 0 < amplitude s + amplitude t := add_pos (Real.exp_pos _) (Real.exp_pos _)
      unfold channel m mass
      field_simp
      rw [← amplitude_sq, ← amplitude_sq]
      ring

theorem covariance_identity (s t : ℝ) :
    E.covariance s t = (amplitude s * E.info s + amplitude t * E.info t) /
      ((amplitude s + amplitude t) * Real.sqrt (E.info s * E.info t)) := by
  unfold covariance
  simp_rw [E.cross_term]
  rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Real.sqrt_mul (E.info_pos s).le]
  unfold scale info
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

assert_kernel_only velocity_deriv
assert_kernel_only displacement_deriv
assert_kernel_only unit_norm
assert_kernel_only displacement_share
assert_kernel_only score_speed
assert_kernel_only covariance_identity
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
