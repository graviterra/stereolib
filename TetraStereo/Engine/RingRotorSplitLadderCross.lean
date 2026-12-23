import TetraStereo.Engine.RingRotorSplitVary
import TetraStereo.Engine.RingRotorSplitArcFinite

/-! # Products of score coefficients under a common bath
Each multiplication uses the innovation identities at the opposite amplitude. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

def shared (s t : ℝ) : List Pair → ℝ
  | [] => 0
  | p::xs =>
    let x := record xs (noise s)
    let y := record xs (noise t)
    z p.v (noise s) p.u x * z p.v (noise t) p.u y +
    w p.v (noise s) p.u x * w p.v (noise t) p.u y +
    β p.v (noise s) p.u x * β p.v (noise t) p.u y * shared s t xs

private theorem half_cross {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s t r a : ℝ) :
    z a (noise s) r x * z a (noise t) r y +
    noise t * k a (noise s) r x * k a (noise t) r y +
    β a (noise s) r x * β a (noise t) r y * x = Bridge.step a (noise s) r x := by
  have ht := first (a := a) (r := r) (noise_pos t).le hy
  rw [w,← mul_assoc,← sq,sq_sqrt (noise_pos t).le] at ht
  rw [← sensitivity (noise_pos s).le hx]
  have hs := second (a := a) (r := r) (noise_pos s).le hx
  unfold z at *
  linear_combination k a (noise s) r x * ht - (a-β a (noise t) r y) * hs

theorem shared_identity (s t : ℝ) (xs : List Pair) :
    (amplitude s+amplitude t)*shared s t xs =
      amplitude s*record xs (noise s) + amplitude t*record xs (noise t) := by
  induction xs with
  | nil => simp [shared,record]
  | cons p xs ih =>
    have hx := (record_regular xs).1 _ (noise_pos s)
    have hy := (record_regular xs).1 _ (noise_pos t)
    have ha (u : ℝ) : √(noise u) = amplitude u := by
      rw [← amplitude_sq,sqrt_sq (show 0 ≤ amplitude u from (exp_pos _).le)]
    have hb := half_cross hx hy s t p.u p.v
    have hc := half_cross hy hx t s p.u p.v
    rw [shared,record]
    simp only [w,ha,Inverse.add]
    simp only [← amplitude_sq] at hb hc ih ⊢
    linear_combination
      amplitude s * hb + amplitude t * hc +
      (β p.v (amplitude s ^ 2) p.u (record xs (amplitude s ^ 2)) *
        β p.v (amplitude t ^ 2) p.u (record xs (amplitude t ^ 2))) * ih

assert_kernel_only shared_identity
end TetraStereo.Engine.RingSaddle.Vary
