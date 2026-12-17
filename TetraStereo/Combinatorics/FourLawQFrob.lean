import TetraStereo.Combinatorics.FourLawQRing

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

abbrev ModRing (n q : ℕ) := AddMonoidAlgebra (ZMod q) (ZMod n)
def reduce (n q : ℕ) : R n →+* ModRing n q :=
  AddMonoidAlgebra.mapRangeRingHom _ (Int.castRingHom _)

variable [Fact q.Prime]

omit [NeZero n] in
theorem mod_at (A : R n) (i : ZMod n) : reduce n q A i = (A i : ZMod q) :=
  AddMonoidAlgebra.mapRangeRingHom_apply _ _ _

omit [NeZero n] in
theorem frob (A : R n) (u : Dir n) (k : ℕ) (e : u.val = (q : ZMod n)^k) :
    reduce n q (move u A) = (reduce n q A)^(q^k) := by
  haveI : CharP (ModRing n q) q := ⟨fun m => by
    rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_eq_zero,CharP.cast_eq_zero_iff]⟩
  conv_lhs => rw [← AddMonoidAlgebra.sum_single A]
  conv_rhs => rw [← AddMonoidAlgebra.sum_single A]
  unfold Finsupp.sum
  rw [map_sum,map_sum,map_sum,sum_pow_char_pow]
  refine sum_congr rfl fun i _ => ?_
  unfold move reduce
  rw [AddMonoidAlgebra.domCongr_single,AddMonoidAlgebra.mapRangeRingHom_single,
    AddMonoidAlgebra.mapRangeRingHom_single,AddMonoidAlgebra.single_pow,ZMod.pow_card_pow]
  change AddMonoidAlgebra.single (i*u.val) _ = _
  rw [e,nsmul_eq_mul,Nat.cast_pow,mul_comm]

/- A product with a Frobenius conjugate can vanish modulo q only if
the polynomial itself vanishes. No extension field is needed. -/
omit [NeZero n] in
theorem reduced (A : R n) (u l : Dir n) (hl : l.val = (q : ZMod n)) (k : ℕ)
    (e : u.val = (q : ZMod n)^k) (z : reduce n q (A * move u A) = 0) :
    ∀ i, (q:ℤ) ∣ A i := by
  rw [map_mul,frob A u k e,← pow_succ'] at z
  have big : q^k+1 ≤ q^(k+1) := by
    have b := (Fact.out : q.Prime).two_le
    have h := Nat.mul_le_mul_left (q^k) b
    rw [pow_succ]
    have pos := pow_pos (Fact.out : q.Prime).pos k
    omega
  have w : reduce n q (move (l^(k+1)) A) = 0 := by
    rw [frob A _ (k+1) (by simp [hl])]
    exact pow_eq_zero_of_le big z
  intro i
  have h := congrArg (fun P : ModRing n q => P (i*(l^(k+1)).val)) w
  change reduce n q _ _ = (0 : ZMod q) at h
  rw [mod_at,move_at,mul_assoc,Units.mul_inv, mul_one,CharP.intCast_eq_zero_iff] at h
  exact h

assert_kernel_only reduced

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
