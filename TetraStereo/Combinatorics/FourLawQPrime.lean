import TetraStereo.Combinatorics.FourLawQLaw

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

theorem orbit (x : ZMod n → Bool) (u : Dir n) (d : Steps n) :
    profile x d u = profile x (Additive.ofMul u+d) 1 := by
  simpa [profile] using congrArg Complex.ofReal (change_step x 1 d.toMul u).symm

theorem prime_blind [Fact p.Prime] (x : ZMod p → Bool) (s : AddChar (Steps p) ℂ) :
    Blind x s ↔ s ≠ 0 ∧ s (rev p) = 1 ∧ coeff (profile x) s 1 = 0 := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2 _⟩,?_⟩
  rintro ⟨nz,ev,zero⟩
  refine ⟨nz,ev,fun j => ?_⟩
  by_cases z : j = 0
  · subst j
    have fixed (d : Steps p) : profile x d 0 = profile x 0 0 := by
      unfold profile
      rw [← signed_read,← signed_read,rescale x 0 d.toMul,zero_mul]
      rfl
    unfold coeff
    simp_rw [fixed,← sum_mul,AddChar.sum_eq_zero_iff_ne_zero.mpr nz,zero_mul]
  let u := Units.mk0 j z
  change coeff (profile x) s u = 0
  unfold coeff
  simp_rw [orbit x u]
  rw [coeff_translate,zero,mul_zero]

/-- One multiplicative spectrum of the ordinary autocorrelation suffices. -/
theorem prime_failure [Fact p.Prime] (hp : 3 ≤ p) (x : ZMod p → Bool) :
    ¬ Selectable x ↔ ∃ s : AddChar (Steps p) ℂ, s ≠ 0 ∧ s (rev p) = 1 ∧
      ∑ d : Steps p, s d * (read [0,1] d.toMul x : ℂ) = 0 := by
  rw [obstruction,or_iff_right (by omega : ¬ p ≤ 2)]
  exact exists_congr (prime_blind x)

assert_kernel_only prime_failure

end Select
end Spectral

end Law

end
end TetraStereo.Four
