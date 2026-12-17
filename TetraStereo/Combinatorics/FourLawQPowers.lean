import TetraStereo.Combinatorics.FourLawQPeak

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Multiplier
open Select
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem safe_powers [Fact p.Prime] (hp : Odd p) (hq : ((p-1)/2).Prime)
    {h : ℕ} (small : h+2 ≤ p) (pos : 0 < h) : Powers p h := by
  intro r hr dv t
  have lo := hr.two_le
  have hi := Nat.le_of_dvd pos dv
  let l : Dir p := Units.mk0 (r:ZMod p) (by
    rw [Ne,ZMod.natCast_eq_zero_iff];intro d;have := Nat.le_of_dvd hr.pos d;omega)
  have nz : Fold.proj p (Additive.ofMul l) ≠ 0 := by
    rw [Ne,← map_zero (Fold.proj p),Fold.fibers]
    change ¬(l = 1 ∨ l = -1)
    rintro (e|e)
    · have e' : (r:ZMod p) = ↑(1:ℕ) := by simpa [l] using congrArg Units.val e
      have := congrArg ZMod.val e'
      rw [ZMod.val_natCast_of_lt (by omega : r<p), ZMod.val_natCast_of_lt (by omega : 1<p)] at this
      omega
    have e' : ((r+1:ℕ):ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_one,show (r:ZMod p) = -1 from congrArg Units.val e,neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at e'
    have := Nat.le_of_dvd (by omega) e'
    omega
  haveI : Fact ((p-1)/2).Prime := ⟨hq⟩
  have size : Nat.card (Fold.Half p) = (p-1)/2 := by
    rw [Nat.card_eq_fintype_card,Fold.size hp]
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j • (Fold.proj p (Additive.ofMul l)) =
      Fold.proj p (Additive.ofMul t) :=
    mem_multiples_of_prime_card (g' := Fold.proj p (Additive.ofMul t)) size nz
  rw [← map_nsmul] at hj
  have u : (l^j = t ∨ l^j = -t) := (Fold.fibers _ _).mp hj
  refine ⟨l,j*2,rfl,?_⟩
  have eq : (l^j)^2 = t^2 := by
    rcases u with g|g <;> rw [g]
    exact neg_sq _
  rw [← eq,pow_mul]
  simp [l]

assert_kernel_only safe_powers

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
