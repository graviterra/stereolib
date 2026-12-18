import TetraStereo.Combinatorics.FourLawUTable

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

def mass (D : Data n) := ∑ i, ∑ j, evenRead D [j,i]
def scoreMass (p k : ℕ) := bias p k ^ 2 * (((p-1:ℕ):ℚ) * p)

def weights (D : Data n) := (range (n+1)).filter fun k => scoreMass n k = mass D

variable [Fact p.Prime] {v : Word p}

theorem mass_eq (v : Word p) :
    mass (parityCounts 6 v) = scoreMass p (ones v).card := by
  have a : total (product []) v = ((p-1:ℕ):ℝ) * p := by
    simp [total,Mount,Dir,product,Fintype.card_units,ZMod.card]
  apply Rat.cast_injective (α := ℝ)
  simp only [mass,Rat.cast_sum,scoreMass,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
  simp_rw [fun j i => measure_even (w := v) [j,i] (by simp) (by decide : Even 2)]
  simp_rw [fun i => moment_succ v [i]]
  rw [← mul_sum]
  have e := moment_succ v []
  simp only [a] at e
  rw [e]
  ring

theorem room (v : Word p) : (ones v).card ≤ p := by
  simpa [ZMod.card] using card_le_univ (ones v)

theorem weight_eq (v : Word p) (k : ℕ) :
    k ∈ weights (parityCounts 6 v) ↔ k = (ones v).card ∨ k = (ones (flip v)).card := by
  have pos : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have pp := (Fact.out : p.Prime).pos
  have non : (((p-1:ℕ):ℚ) * p) ≠ 0 := by positivity
  have f : (ones (flip v)).card + (ones v).card = p := by
    have e := wt_flip v
    rw [wt_card,wt_card] at e
    exact_mod_cast (show ((ones (flip v)).card:ℝ) + (ones v).card = p by linarith)
  rw [weights,mem_filter,mem_range,mass_eq,scoreMass,scoreMass,
    mul_left_inj' non,sq_eq_sq_iff_eq_or_eq_neg]
  have fc : ((ones (flip v)).card:ℚ) + (ones v).card = p := by exact_mod_cast f
  unfold bias
  constructor
  · rintro ⟨_,e|e⟩
    · left; exact_mod_cast (show (k:ℚ) = (ones v).card by linarith)
    · right; exact_mod_cast (show (k:ℚ) = (ones (flip v)).card by linarith)
  rintro (rfl|rfl)
  · exact ⟨Nat.lt_succ_of_le (room v),Or.inl rfl⟩
  exact ⟨Nat.lt_succ_of_le (room _),Or.inr (by linarith)⟩

assert_kernel_only weight_eq

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
