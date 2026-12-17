import TetraStereo.Combinatorics.FourLawQSpan

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

def amplitude (f : Steps n → ℂ) (s : AddChar (Steps n) ℂ) := ∑ d, s d * f d

/-- The entire space of synthesizable responses is characterized by
its missing modes. Affine constants supply the trivial character. -/
theorem synthesis (f : Steps n → ℂ) :
    Built x f ↔ ∀ s : AddChar (Steps n) ℂ, s ≠ 0 →
      (∀ j, coeff (profile x) s j = 0) → amplitude f s = 0 := by
  classical
  constructor
  · rintro ⟨c,b,h⟩ s nz vanish
    unfold amplitude
    simp_rw [h,mul_add,mul_sum,sum_add_distrib]
    rw [← sum_mul,AddChar.sum_eq_zero_iff_ne_zero.mpr nz,zero_mul,zero_add,sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (s _) (b j),← mul_sum]
    exact mul_eq_zero_of_right _ (vanish j)
  intro h
  have waves (s : AddChar (Steps n) ℂ) :
      Built x (fun d => amplitude f s * s (-d)) := by
    by_cases sz : s = 0
    · subst s
      simp only [AddChar.zero_apply,mul_one]
      exact Built.scalar _
    by_cases e : ∃ j, coeff (profile x) s j ≠ 0
    · obtain ⟨j,hj⟩ := e
      exact (visible _ j hj).mul _
    push Not at e
    simp only [h s sz e,zero_mul]
    exact Built.scalar _
  have all := Built.sum (F := fun s d => amplitude f s * s (-d)) waves
  have id (d : Steps n) : ∑ s : AddChar (Steps n) ℂ, amplitude f s * s (-d) =
      (Fintype.card (Steps n) : ℂ) * f d := by
    simp_rw [mul_comm (amplitude f _)]
    exact inversion (fun d (_ : Unit) => f d) () d
  have nz : (Fintype.card (Steps n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [id,inv_mul_cancel_left₀ nz] using all.mul (Fintype.card (Steps n) : ℂ)⁻¹

def target (a : Steps n) (d : Steps n) : ℂ :=
  (if d = a then 1 else 0) + (if d = rev n + a then 1 else 0)

theorem target_amplitude (a : Steps n) (s : AddChar (Steps n) ℂ) :
    amplitude (target a) s = (1 + s (rev n)) * s a := by
  simp [amplitude,target,mul_add,mul_ite,sum_add_distrib,add_mul,s.map_add_eq_mul]

omit [NeZero n] in
theorem reversal (s : AddChar (Steps n) ℂ) : s (rev n) = 1 ∨ s (rev n) = -1 := by
  have h : rev n + rev n = 0 := by
    change Additive.ofMul ((-1 : Dir n)*(-1)) = Additive.ofMul 1
    rw [neg_one_mul,neg_neg]
  have e : s (rev n)^2 = (1 : ℂ)^2 := by
    rw [sq,← s.map_add_eq_mul,h];simp
  exact sq_eq_sq_iff_eq_or_eq_neg.mp e

assert_kernel_only synthesis

end Select
end Spectral

end Law

end
end TetraStereo.Four
