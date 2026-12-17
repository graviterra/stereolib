import TetraStereo.Combinatorics.FourLawQRegular

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

def Centered (x : ZMod p → Bool) :=
  ∃ c : ZMod p, ∀ i, x (c+i*4) = x (c+i)

theorem small_unit (r : ℕ) (lo : 0 < r) (hi : r < p) : (r : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun d => hi.not_ge (Nat.le_of_dvd lo d)

theorem center_of_flat (hp : Odd p) (hq : ((p-1)/2).Prime) (flat : Flat x) :
    Centered x := by
  have lo := hq.two_le
  have two : (2:ZMod p) ≠ 0 := by simpa using small_unit 2 (by decide) (by omega : 2<p)
  have three : (3:ZMod p) ≠ 0 := by simpa using small_unit 3 (by decide) (by omega : 3<p)
  let u : Dir p := Units.mk0 2 two
  obtain ⟨g,h⟩ := Multiplier.shift_square hp hq flat u
  have sq : (u^2).val = 4 := by simp [u];ring
  let c := -4*g/3
  refine ⟨c,fun i => ?_⟩
  have e := h (c+i+g)
  rw [sq,add_sub_cancel_right] at e
  have ec : (c+i+g)*4 = c+i*4 := by
    unfold c
    field_simp
    ring
  rwa [ec] at e

theorem generate_four (hp : Odd p) (hq : ((p-1)/2).Prime) (large : 7 ≤ p) (d : Dir p) :
    ∃ j : ℕ, (4:ZMod p)^j = d.val ∨ (4:ZMod p)^j = -d.val := by
  have nz (r : ℕ) (lo : 0 < r) (hi : r ≤ 5) : (r:ZMod p) ≠ 0 :=
    small_unit r lo (by omega)
  have four : (4:ZMod p) ≠ 0 := by simpa using nz 4 (by decide) (by decide)
  let u : Dir p := Units.mk0 4 four
  have non : proj p (Additive.ofMul u) ≠ 0 := by
    rw [Ne,← map_zero (proj p),fibers]
    change ¬(u = 1 ∨ u = -1)
    rintro (e|e)
    · have g : (4:ZMod p) = 1 := congrArg Units.val e
      apply nz 3 (by decide) (by decide)
      rw [show ((3:ℕ):ZMod p) = 4-1 by norm_num,g,sub_self]
    have g : (4:ZMod p) = -1 := congrArg Units.val e
    apply nz 5 (by decide) (by decide)
    rw [show ((5:ℕ):ZMod p) = 4+1 by norm_num,g,neg_add_cancel]
  haveI : Fact ((p-1)/2).Prime := ⟨hq⟩
  have sz : Nat.card (Half p) = (p-1)/2 := by rw [Nat.card_eq_fintype_card,size hp]
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j • proj p (Additive.ofMul u) = proj p (Additive.ofMul d) :=
    mem_multiples_of_prime_card (g' := proj p (Additive.ofMul d)) sz non
  rw [← map_nsmul,fibers] at hj
  change u^j = d ∨ u^j = -d at hj
  refine ⟨j,?_⟩
  change (u.val)^j = d.val ∨ (u.val)^j = -d.val
  rcases hj with e|e
  · exact Or.inl (by simpa using congrArg Units.val e)
  exact Or.inr (by simpa using congrArg Units.val e)

assert_kernel_only center_of_flat
assert_kernel_only generate_four

end Fold
end Spectral

end Law

end
end TetraStereo.Four
