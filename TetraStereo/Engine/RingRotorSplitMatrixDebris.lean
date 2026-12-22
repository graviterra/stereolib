import TetraStereo.Engine.RingRotorSplitMatrixVicinity

/-! # Summable local errors in the selected signed coordinate -/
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


omit J in
def signal (S : Model (Fin 2)) (a : Plane) (n : ℕ) : ℝ := (-1:ℝ)^(n+1) * S.base a n

omit J in
lemma magnitude (S : Model (Fin 2)) (a : Plane) (n : ℕ) :
    |signal S a n| = |S.base a n| := by simp [signal]

lemma nonzero (n : ℕ) : signal S a n ≠ 0 :=
  abs_pos.mp (by rw [magnitude]; exact H.pivot_pos J.ne n)

lemma ratio_bound (n : ℕ) (z : Plane) :
    ‖z (S.pivot a n) / signal S a n‖ ≤ (2*σ/α) * (‖z‖ / ‖S.P n a‖) := by
  rw [norm_div,Real.norm_eq_abs (signal _ _ _),magnitude]
  have hb := H.pivot_pos J.ne n
  have hp := H.nonzero n J.ne
  have hα := H.friction
  refine (div_le_div_of_nonneg_right (PiLp.norm_apply_le z _) hb.le).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (H.pivot_lower n (a := a)) (norm_nonneg z)]

variable {r q : Record (Fin 2)} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n v, ‖(S.B (n+1)).symm v‖ ≤ C*‖v‖)
    (hF : ∀ n v w, ‖S.cell n v - S.cell n w‖ ≤ C*‖v-w‖)
    (hm : Summable (fun j => ‖r j-q j‖ / ‖S.P (j+1) a‖))

omit J in
include hm hF in
lemma cell_summable : Summable (fun j => ‖S.cell j (q j) - S.cell j (r j)‖ / ‖S.P (j+1) a‖) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hm.mul_left C)
  rw [norm_sub_rev (r j),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hF j _ _) (norm_nonneg _)

include hC hm hB hF in
lemma local_summable :
    Summable (fun n => (S.nearby n (r n) (r (n+1)) - S.nearby n (q n) (q (n+1)))
      (S.pivot a n) / signal S a n) := by
  let K := (C + α*(2*C/ρ))/σ
  have hα := H.friction
  have hρ := H.positive
  have hσ := H.amplitude
  have hk : 0 ≤ K := by unfold K; positivity
  have hs := hm.add (hm.comp_injective (add_left_injective (1:ℕ)))
  refine ((hs.mul_left K).mul_left (2*σ/α)).of_norm_bounded fun n => ?_
  refine (J.ratio_bound n _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (div_le_div_of_nonneg_right (H.nearby_bound hC hB hF n _ _ _ _) (norm_nonneg _)).trans ?_
  rw [mul_div_assoc,add_div ‖r n-q n‖]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hk
  · exact div_le_div_of_nonneg_left (norm_nonneg _) (H.nonzero _ J.ne) (H.limits n _).2
  · have hp : ‖S.P (n+2) a‖ ≤ ‖S.P n a‖ := (H.limits (n+1) _).2.trans (H.limits n _).2
    exact div_le_div_of_nonneg_left (norm_nonneg _) (H.nonzero _ J.ne) hp

assert_kernel_only local_summable
assert_kernel_only cell_summable
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
