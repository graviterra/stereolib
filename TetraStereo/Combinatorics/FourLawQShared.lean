import TetraStereo.Combinatorics.FourLawQConstant

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

def anchor (n : ℕ) : Channel n 3 := ⟨[0,1],by simp⟩

theorem outer (t : Tie6 x y) : Deck 2 (light 3 x) (light 3 y) :=
  light_deck (by decide) le_rfl t.same t.ub t.eq

theorem shared (t : Tie6 x y) (s : AddChar (Steps n) ℂ) (i : Channel n 3) :
    coeff (light 3 x) s i = 0 ↔ coeff (light 3 y) s i = 0 := by
  have h := pair_identity (outer t) le_rfl s i
  constructor
  · intro e
    rw [e,zero_mul] at h
    by_contra nz
    exact mul_ne_zero nz ((light_rat _ _).neg _ _ nz) h.symm
  intro e
  rw [e,zero_mul] at h
  by_contra nz
  exact mul_ne_zero nz ((light_rat _ _).neg _ _ nz) h

theorem common_blind [Fact p.Prime] {v w : ZMod p → Bool}
    (t : Tie6 v w) (s : AddChar (Steps p) ℂ) :
    Blind v s ↔ Blind w s := by
  rw [prime_blind,prime_blind]
  exact and_congr_right fun _ => and_congr_right fun _ => shared t s (anchor p)

theorem pin_channel (t : Tie6 x y) (s : AddChar (Steps n) ℂ) (i j : Channel n 3)
    (c : ℂ) (e : coeff (light 3 x) s i = c * coeff (light 3 y) s i)
    (live : coeff (light 3 x) s i ≠ 0) :
    coeff (light 3 x) s j = c * coeff (light 3 y) s j := by
  have mixed (a : Channel n 3) :
      coeff (light 3 x) s a * coeff (light 3 x) (-s) i =
      coeff (light 3 y) s a * coeff (light 3 y) (-s) i := by
    simpa [spectrum] using (outer t).relation [(s,a),(-s,i)] (by simp) (by simp [modes])
  have nz : coeff (light 3 y) s i ≠ 0 := mt (shared t s i).mpr live
  have u : c * coeff (light 3 x) (-s) i = coeff (light 3 y) (-s) i := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,mul_comm _ c,← e,mixed]
  apply mul_right_cancel₀ ((light_rat _ _).neg _ _ live)
  rw [mixed,← u,mul_left_comm,mul_assoc]

assert_kernel_only common_blind
assert_kernel_only pin_channel

end Select
end Spectral

end Law

end
end TetraStereo.Four
