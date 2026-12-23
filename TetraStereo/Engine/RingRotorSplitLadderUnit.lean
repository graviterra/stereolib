import TetraStereo.Engine.RingRotorSplitLadderIntegral
import TetraStereo.Engine.RingRotorSplitBiasNewPScore

/-! # Normalized covariance and all two-level projections on the infinite bath -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
open Spectral
open TetraStereo.Engine.RingSaddle.Profile (energy)
variable (S : ℕ → Pair) (i : ℕ)

def rho (s t : ℝ) := Spectral.mix (t-s) (energy (infoAt S i) t - energy (infoAt S i) s)

theorem rho_kernel (s t : ℝ) :
    kernel (infoAt S i) s t / (√(infoAt S i (noise s))*√(infoAt S i (noise t))) =
      rho S i s t := by
  have hi := info_pos S i _ (noise_pos s)
  have hj := info_pos S i _ (noise_pos t)
  have hp := Real.sqrt_pos.mpr hi
  have hq := Real.sqrt_pos.mpr hj
  have he (x : ℝ) : energy (infoAt S i) x = log (√(infoAt S i (noise x))) :=
    (log_sqrt (info_pos S i _ (noise_pos x)).le).symm
  have hh : exp (s-t) = amplitude t / amplitude s := by
    rw [show s-t = -t- -s by ring,exp_sub]; rfl
  rw [rho,Spectral.mix,neg_sub t s,neg_sub,show -(t-s-(energy (infoAt S i) t-energy (infoAt S i) s)) =
      s-t+(energy (infoAt S i) t-energy (infoAt S i) s) by ring,exp_add,hh,exp_sub,exp_sub,
      he,he,exp_log hp,exp_log hq,kernel]
  have hu : 0 < amplitude s := exp_pos _
  have hv : 0 < amplitude t := exp_pos _
  field_simp
  simp only [Real.sq_sqrt hi.le, Real.sq_sqrt hj.le]

theorem rho_symm (s t : ℝ) : rho S i t s = rho S i s t := by
  rw [← rho_kernel, ← rho_kernel, kernel,kernel]
  ring

theorem rho_self (s : ℝ) : rho S i s s = 1 := by norm_num [rho,Spectral.mix]

theorem quadratic_two (s t a b : ℝ) :
    (∑ j : Bool, ∑ k : Bool,
     (cond j a b / √(infoAt S i (noise (cond j s t)))) *
     (cond k a b / √(infoAt S i (noise (cond k s t)))) *
       kernel (infoAt S i) (cond j s t) (cond k s t)) =
      a^2+b^2+2*a*b*rho S i s t := by
  have hr (j k : Bool) : (cond j a b / √(infoAt S i (noise (cond j s t)))) *
      (cond k a b / √(infoAt S i (noise (cond k s t)))) *
      kernel (infoAt S i) (cond j s t) (cond k s t) =
      cond j a b * cond k a b * rho S i (cond j s t) (cond k s t) := by
    rw [← rho_kernel]; ring
  simp only [hr,Fintype.sum_bool,cond_true,cond_false,rho_self,rho_symm S i s t]
  ring

theorem full_pair (s t : ℝ) : Arc.PairLaw stream (entire S i s) (entire S i t) (rho S i s t) := by
  intro a b
  rw [← quadratic_two]
  refine Eq.trans ?_ (full_projection S (fun j : Bool => cond j s t)
    (fun j => cond j a b / √(infoAt S i (noise (cond j s t)))) i)
  apply congrArg (Measure.map · stream)
  funext ω
  simp only [Fintype.sum_bool,cond_true,cond_false,entire]
  ring

theorem full_bound (s t : ℝ) : rho S i s t ∈ Icc (-1:ℝ) 1 := by
  have hn (a b : ℝ) : 0 ≤ a^2+b^2+2*a*b*rho S i s t := by
    rw [← quadratic_two]
    exact full_nonneg S (fun j : Bool => cond j s t)
      (fun j => cond j a b / √(infoAt S i (noise (cond j s t)))) i
  constructor <;> linarith [hn 1 1, hn 1 (-1)]

assert_kernel_only full_pair
assert_kernel_only full_bound
end TetraStereo.Engine.RingSaddle.Vary
