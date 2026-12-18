import TetraStereo.Combinatorics.FourLawVJoint

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {u : (ZMod p)ˣ} {s : AddChar (ZMod p) ℂ}
local notation "S" => (Fintype.card (Cyc u) : ℝ)
local notation "R" => ((p:ℝ) - S)
local notation "B" => (univ.erase (0 : ZMod p))

variable (u)
theorem tail (M : List (Mode p)) (six : M.length = 6) (nz : ∀ t ∈ M, t.1 ≠ 0) :
    ∑ z ∈ B, ‖bundle u M z‖ ≤ S * R ^ 3 := by
  obtain _ | ⟨a,M⟩ := M
  · simp at six
  obtain _ | ⟨b,M⟩ := M
  · simp at six
  have four : M.length = 4 := by simp at six;omega
  have va := nz a (by simp)
  have vb := nz b (by simp)
  have nm (t) (ht : t ∈ M) := nz t (by simp [ht])
  have per (z : ZMod p) (hz : z ∈ B) : ‖bundle u (a::b::M) z‖ ≤
      (‖wave u a.1 z‖^2 + ‖wave u b.1 z‖^2) * (R ^ 2 / 2) := by
    have d := bound_square u M nm z (mem_erase.mp hz).1
    rw [four,show R ^ 4 = (R ^ 2)^2 by ring] at d
    have c : ‖bundle u M z‖ ≤ R ^ 2 := by
      nlinarith only [d,sq_nonneg R,norm_nonneg (bundle u M z)]
    change ‖wave u a.1 z * (wave u b.1 z * bundle u M z)‖ ≤ _
    rw [norm_mul,norm_mul,← mul_assoc]
    calc
      _ ≤ (‖wave u a.1 z‖^2 + ‖wave u b.1 z‖^2) / 2 * R ^ 2 :=
        mul_le_mul (by nlinarith only [sq_nonneg (‖wave u a.1 z‖ - ‖wave u b.1 z‖)])
          c (norm_nonneg _) (by positivity)
      _ = _ := by ring
  apply (sum_le_sum per).trans
  rw [← sum_mul,sum_add_distrib,rest u va,rest u vb]
  exact le_of_eq (by ring)

theorem closes (big : R ^ 3 < S ^ 5) : Closes u := by
  intro M six nz
  have e : ∑ z, (0 : AddChar (ZMod p) ℂ) z * bundle u M z ≠ 0 := by
    simp only [AddChar.zero_apply,one_mul]
    intro zero
    rw [← add_sum_erase _ _ (mem_univ (0:ZMod p)),add_eq_zero_iff_eq_neg] at zero
    have h : S ^ 6 ≤ S * R ^ 3 := by
      rw [← six,← at_origin u M,zero,norm_neg]
      exact (norm_sum_le _ _).trans (tail u M six nz)
    exact (mul_lt_mul_of_pos_left big (by positivity : 0 < S)).not_ge
      (by rw [← pow_succ' S 5];exact h)
  simpa only [zero_add] using joint u M 0 e

assert_kernel_only closes

end Closing
end Spectral

end Law

end
end TetraStereo.Four
