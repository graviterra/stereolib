import TetraStereo.Combinatorics.FourLawWBoth

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable (K : Projector x)

theorem two_steps (b : Word n) (t : ℝ) (i : ℕ) :
    dot x (walk K b t (K.P b) i) (walk K b t (K.P b) (i+2)) =
      mass x (walk K b t (K.P b) (i+1)) := by
  rw [← dot_self]
  exact (mixed K _ _ (walk_cost K b t (K.cost b) i)
    (walk_cost K b t (K.cost b) (i+1))).symm

theorem row_convex (b : Word n) (t a : ℝ) (i : ℕ) :
    2*a*mass x (walk K b t (K.P b) (i+1)) ≤
    a^2 * mass x (walk K b t (K.P b) i) + mass x (walk K b t (K.P b) (i+2)) := by
  rw [← two_steps,dot,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => by
    nlinarith only [sq_nonneg
      (a*walk K b t (K.P b) i z - walk K b t (K.P b) (i+2) z)]

theorem all_convex (t a : ℝ) (i : ℕ) :
    2*a*totalReturn K t (i+1) ≤ a^2*totalReturn K t i + totalReturn K t (i+2) := by
  rw [total_mass,total_mass,total_mass,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun b _ => row_convex K b t a i

variable (L : Projector (flip x))

theorem joint_convex (a : ℝ) (i : ℕ) :
    2*a*joint K L (i+1) ≤ a^2*joint K L i + joint K L (i+2) := by
  unfold joint
  linarith only [all_convex K (speed n) a i,all_convex L (speed n) a i]

theorem gain_monotone :
    Monotone (fun i => joint K L (i+1) - joint K L i) := by
  refine monotone_nat_of_le_succ fun i => ?_
  change joint K L (i+1) - joint K L i ≤ joint K L (i+2) - joint K L (i+1)
  linarith [joint_convex K L 1 i]

theorem rising_forever {i : ℕ} (h : joint K L i < joint K L (i+1)) :
    ∀ j ≥ i, joint K L j < joint K L (j+1) := by
  intro j hj
  exact sub_pos.mp ((sub_pos.mpr h).trans_le (gain_monotone K L hj))

theorem joint_nonneg (i : ℕ) : 0 ≤ joint K L i :=
  add_nonneg (total_nonnegative _ _ _) (total_nonnegative _ _ _)

/-- Once any gain has appeared the ratio is bounded away from one. -/
theorem log_convex (i : ℕ) :
    joint K L (i+1)^2 ≤ joint K L i * joint K L (i+2) := by
  rcases (joint_nonneg K L i).eq_or_lt with h|h
  · have z : joint K L (i+1) = 0 := by
      by_contra nz
      let a := (joint K L (i+2)+1) / (2 * joint K L (i+1))
      have e : 2*a*joint K L (i+1) = joint K L (i+2)+1 := by unfold a;field_simp
      have u := joint_convex K L a i
      rw [← h] at u
      linarith
    rw [z,← h];norm_num
  have u := joint_convex K L (joint K L (i+1)/joint K L i) i
  field_simp at u
  linarith

assert_kernel_only rising_forever
assert_kernel_only log_convex
#print axioms log_convex

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
