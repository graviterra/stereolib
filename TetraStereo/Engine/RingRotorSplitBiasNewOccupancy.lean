import TetraStereo.Engine.RingRotorSplitBiasNewNoTurnLaw
import TetraStereo.Engine.RingRotorSplitFisher

/-! # Exact probability of a turn between two positive ranges -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

def cothScale (x c : ℝ) := x * Fisher.c (x*c)

theorem edge_coth (hx : 0 < x) (hc : 0 < c) :
    Fisher.c (x*c) = 2 / edge x c - 1 := by
  have he : exp (x*c) * edge x c = 2*sinh (x*c) := by
    rw [edge,mul_sub,mul_one,← exp_add,show x*c + -(2*x*c) = -(x*c) by ring,sinh_eq]
    ring
  have hh := sinh_pos_iff.mpr (mul_pos hx hc)
  have ht := edge_pos hx hc
  have hj : cosh (x*c) = exp (x*c) - sinh (x*c) := by rw [cosh_eq,sinh_eq]; ring
  rw [Fisher.c,hj]
  field_simp
  linarith

theorem occupancy_algebra (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    1 - edge x c / edge x d * (1 - edge x (d-c) * signError (2*x*c)) =
      c * (cothScale x c - cothScale x d) := by
  have hd' := hc.trans hd
  have h₁ := edge_pos hx hc
  have h₂ := edge_pos hx hd'
  have h : edge x (d-c) = 1 - (1-edge x d) * exp (2*x*c) := by
    unfold edge
    rw [sub_sub_cancel,← exp_add]
    congr 2
    ring
  have e : exp (2*x*c)-1 = exp (2*x*c) * edge x c := by
    rw [edge,mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero]
  rw [cothScale,cothScale,edge_coth hx hc,edge_coth hx hd',h,signError,e]
  field_simp
  linear_combination -(exp (2*x*c) * (2*x*c - edge x c) + (1-(1-edge x d)*exp (2*x*c))) * e

theorem Process.occupancy (P : Process μ ℱ B) (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    (P.law x).real (vacant c d)ᶜ = c * (cothScale x c - cothScale x d) := by
  rw [probReal_compl_eq_one_sub (P.canonical.history_sub _ _ (P.vacant_meas hc hd)),
    P.noTurn_law hc hd hx,occupancy_algebra hx hc hd]

assert_kernel_only Process.occupancy
end TetraStereo.Engine.RingSaddle.Wiener
