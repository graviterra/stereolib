import TetraStereo.Combinatorics.FourLawZConjugate

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

theorem phase (hx : Rational x) (eq : Deck 3 x y)
    {i : I} (nz : coeff x s i ≠ 0) {r : ℂ} (w : Wave x y 2 s r) :
    coeff y s i = r * coeff x s i := by
  have h := (Wave.base (y := y) i nz).compare w (Wave.base i (hx.neg s i nz)) eq
    (by decide) (by decide)
  rw [← h,ratio,div_mul_cancel₀ _ nz]

theorem torsion (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {i : I} (nz : coeff x s i ≠ 0)
    (hm : 0 < m) (odd : Odd m) (kill : m • s = 0) :
    ratio x y s i ^ m = 1 := by
  let r := ratio x y s i
  have link : coeff y s i = r * coeff x s i := (div_mul_cancel₀ _ nz).symm
  have ne : r ≠ 0 := by
    apply div_ne_zero _ nz
    intro z
    have h := pair_identity eq (by decide) s i
    rw [z,zero_mul] at h
    exact mul_ne_zero nz (hx.neg _ _ nz) h
  have cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨b,hb⟩ := odd;omega)
  have step (j : ℕ) :
      coeff y ((2^j : ℕ) • s) i = r^(2^j) * coeff x ((2^j : ℕ) • s) i := by
    induction j with
    | zero => simpa using link
    | succ j ih =>
      have live := survives hx hm kill nz (cop.pow_left j)
      have w := Wave.base (y := y) i live
      rw [ratio,ih,mul_div_cancel_right₀ _ live] at w
      have t := w.mul w
      rw [← add_smul,← two_mul ((2:ℕ)^j),← pow_succ' 2 j,← sq,← pow_mul,← pow_succ 2 j] at t
      exact phase hx eq (survives hx hm kill nz (cop.pow_left (j+1))) t
  let k := m.totient
  have km : 2^k ≡ 1 [MOD m] := Nat.ModEq.pow_totient cop
  have more : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr hm).ne'
  have d : m ∣ 2^k-1 := Nat.modEq_zero_iff_dvd.mp (by
    have := km.sub_right (show 1 ≤ 2^k by omega) le_rfl
    simpa using this)
  have odd : ¬ 2 ∣ 2^k-1 := by
    have kp : k ≠ 0 := (Nat.totient_pos.mpr hm).ne'
    have t := dvd_pow_self (2:ℕ) kp
    omega
  refine descend hx hy nz (by omega : 0 < 2^k-1) d kill odd ?_ link
  have sk : (2^k : ℕ) • s = s := by
    rw [nsmul_eq_nsmul_iff_modEq.mpr (km.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)),one_smul]
  have u := step k
  rw [sk,link] at u
  have v := mul_right_cancel₀ nz u
  change r ^ _ = 1
  apply mul_right_cancel₀ ne
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2^k),one_mul,v.symm]

/-- Each individual active mode with odd period determines every power at cost two. -/
theorem powers (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {i : I} (nz : coeff x s i ≠ 0)
    (hm : 0 < m) (odd : Odd m) (kill : m • s = 0) (j : ℕ) :
    Wave x y 2 (j • s) (ratio x y s i ^ j) := by
  let r := ratio x y s i
  have root := torsion hx hy eq nz hm odd kill
  have unit (u : ℕ) (hu : u.Coprime m) : Wave x y 1 (u • s) (r ^ u) := by
    have live := survives hx hm kill nz hu
    have w := Wave.base (y := y) i live
    have e := conjugate hx hy hm kill root (div_mul_cancel₀ _ nz).symm hu
    rw [ratio,e,mul_div_cancel_right₀ _ live] at w
    exact w
  obtain ⟨u,v,hu,hv,he⟩ := two_units m ((j+j*m)/2) hm.ne'
  have uv : u+v ≡ j [MOD m] := by
    have even : Even (j+j*m) := by
      obtain ⟨b,hb⟩ := odd
      exact ⟨j+j*b,by rw [hb];ring⟩
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp even)] at he
    exact he.trans (by simp [Nat.ModEq])
  have w := (unit u hu).mul (unit v hv)
  rw [← add_smul,← pow_add,nsmul_eq_nsmul_iff_modEq.mpr
    (uv.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill))] at w
  have e : r^(u+v) = r^j := by
    rw [← pow_mod_orderOf r (u+v),← pow_mod_orderOf r j]
    exact congrArg (fun n : ℕ => r^n) (uv.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr root))
  rw [e] at w
  exact w

assert_kernel_only powers

end
end TetraStereo.Four.Law.Spectral.Binary
