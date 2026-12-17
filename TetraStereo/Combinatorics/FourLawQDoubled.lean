import TetraStereo.Combinatorics.FourLawQRoot

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

theorem doubled (hp : Odd p) (hx : Rational x) (hy : Rational y)
    (nx : coeff x s () ≠ 0) (ny : coeff y s () ≠ 0)
    (e : coeff y (2 • s) () * coeff x s () ^ 2 =
      coeff x (2 • s) () * coeff y s () ^ 2) :
    ∃ r : ℂ, r^p = 1 ∧ coeff y s () = r * coeff x s () := by
  let r := coeff y s () / coeff x s ()
  have link : coeff y s () = r * coeff x s () := (div_mul_cancel₀ _ nx).symm
  have ne : r ≠ 0 := div_ne_zero ny nx
  have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨m,hm⟩ := hp;omega)
  have step (i : ℕ) :
      coeff y ((2^i : ℕ) • s) () = r^(2^i) * coeff x ((2^i : ℕ) • s) () := by
    induction i with
    | zero => simpa using link
    | succ i ih =>
      have co := cop.pow_left i
      have nz := hx.unit s () (u := 2^i) (by rwa [ZMod.card]) nx
      have a := propagate hx hy e co
      rw [ih,mul_pow] at a
      rw [pow_succ' 2 i,mul_smul,show (2:ℕ) * 2^i = 2^i * 2 from mul_comm _ _,pow_mul]
      apply mul_right_cancel₀ (pow_ne_zero 2 nz)
      rw [a]
      ring
  let k := p.totient
  have km : 2^k ≡ 1 [MOD p] := Nat.ModEq.pow_totient cop
  have more : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr (Fact.out : p.Prime).pos).ne'
  have d : p ∣ 2^k-1 := Nat.modEq_zero_iff_dvd.mp (by
    have := km.sub_right (show 1 ≤ 2^k by omega) le_rfl
    simpa using this)
  have odd : ¬ 2 ∣ 2^k-1 := by
    have kp : k ≠ 0 := (Nat.totient_pos.mpr (Fact.out : p.Prime).pos).ne'
    have t := dvd_pow_self (2:ℕ) kp
    omega
  refine ⟨r,descent hx hy nx (by omega : 0 < 2^k-1) d odd ?_ link,link⟩
  have sk : (2^k : ℕ) • s = s := by
    ext a
    rw [AddChar.nsmul_apply,← s.map_nsmul_eq_pow]
    have h : addOrderOf a ∣ p := by
      simpa only [ZMod.card] using (show addOrderOf a ∣ Fintype.card (ZMod p) from addOrderOf_dvd_card)
    rw [nsmul_eq_nsmul_iff_modEq.mpr (km.of_dvd h),one_smul]
  have u := step k
  rw [sk,link] at u
  have v := mul_right_cancel₀ nx u
  apply mul_right_cancel₀ ne
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2^k),one_mul,v.symm]

assert_kernel_only doubled

end Mirror
end Spectral

end Law

end
end TetraStereo.Four
