import TetraStereo.Combinatorics.FourLawWStep

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable (K : Projector x)

/-- Two completions of the square, one in the ordinary metric and
one in the nonnegative overlap metric. -/
theorem first_sq (b : Word n) (t : ℝ) (o : Order raw 2 f) (a : ℝ) :
    2*a*rate x b t f ≤ mass x (advance K b t f) + a^2 * mass x f := by
  rw [← on_diag K b t o,dot,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith [sq_nonneg (advance K b t f z - a*f z)]

theorem second_sq (s : Safe x b t) (f : Scalar n) (a : ℝ) :
    2*a * mass x (advance K b t f) ≤
      rate x b t (advance K b t f) + a^2 * rate x b t f := by
  rw [← dot_self,paired K b t f (stays K b t f)]
  unfold rate
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z hz => by
    nlinarith [mul_nonneg (s z hz) (sq_nonneg (advance K b t f z - a*f z))]

theorem rise (s : Safe x b t) (o : Order raw 2 f) :
    t * scoreAt x b f + mass x (fun z => advance K b t f z - f z) ≤
      t * scoreAt x b (advance K b t f) := by
  have e : mass x (fun z => advance K b t f z - f z) =
      mass x (advance K b t f) - 2 * rate x b t f + mass x f := by
    rw [← on_diag K b t o]
    unfold mass dot
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h := second_sq K s f 1
  rw [rate_eq,rate_eq] at h
  rw [e,rate_eq]
  linarith

theorem one_step (s : Safe x b t) (ht : 0 < t) (hb : b ∈ blocks x)
    (o : Order raw 2 f)
    (h : 0 < t * scoreAt x b f + mass x (fun z => advance K b t f z - f z)) :
    Wins x :=
  ⟨b,hb,_,stays K b t f,pos_of_mul_pos_right (h.trans_le (rise K s o)) ht.le⟩

/-- A positive score cannot decay. A positive relative score forces
the squared norm to grow by a fixed factor at every subsequent update. -/
theorem amplify (s : Safe x b t) (o : Order raw 2 f) {a : ℝ} (ha : 0 ≤ a)
    (h : a * mass x f ≤ rate x b t f) :
    a^2 * mass x f ≤ mass x (advance K b t f) ∧
    a * mass x (advance K b t f) ≤ rate x b t (advance K b t f) := by
  have h1 := first_sq K b t o a
  have h2 := second_sq K s f a
  have r : a * rate x b t f ≤ mass x (advance K b t f) := by
    linarith [mul_le_mul_of_nonneg_left h ha]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h ha]
  linarith [mul_le_mul_of_nonneg_left r ha]

assert_kernel_only rise
assert_kernel_only one_step
assert_kernel_only amplify

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
