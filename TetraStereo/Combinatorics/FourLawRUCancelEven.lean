import TetraStereo.Combinatorics.FourLawZFour

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

theorem even_unit (p N : ℕ) (hn : N ≠ 0) (even : 2 ∣ p) :
    ∃ k : ℕ, k.Coprime N ∧ (p*k+1).Coprime N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,by simp,by simp⟩
  | prime_pow q b hq hb =>
    by_cases h : q ∣ p*1+1
    · have n2 : ¬ q ∣ 2 := by
        intro e
        have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e
        subst q
        omega
      refine ⟨2,hq.coprime_pow_of_not_dvd n2,hq.coprime_pow_of_not_dvd ?_⟩
      intro e
      have d := Nat.dvd_sub (dvd_mul_of_dvd_left h 2) e
      rw [show (p*1+1)*2-(p*2+1)=1 by omega] at d
      exact hq.ne_one (Nat.eq_one_of_dvd_one d)
    exact ⟨1,by simp,hq.coprime_pow_of_not_dvd h⟩
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,h,g⟩ := ia (by omega)
    obtain ⟨v,i,j⟩ := ib (by omega)
    obtain ⟨r,ru,rv⟩ := Nat.chineseRemainder co u v
    exact ⟨r,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans h,rv.gcd_eq.trans i⟩,
      Nat.coprime_mul_iff_right.mpr ⟨((ru.mul_left p).add_right 1).gcd_eq.trans g,
        ((rv.mul_left p).add_right 1).gcd_eq.trans j⟩⟩


variable {N : ℕ}
theorem even_descend (hx : Rational x) (hy : Rational y) {i : I} (nz : coeff x s i ≠ 0)
    (hn : 0 < N) (d : m ∣ N) (kill : m • s = 0) (even : 2 ∣ m) {r : ℂ}
    (root : r^N = 1) (e : coeff y s i = r * coeff x s i) : r^m = 1 := by
  obtain ⟨k,hk,hu⟩ := even_unit m N hn.ne' even
  have fixs : (m*k+1) • s = s := by
    rw [succ_nsmul,mul_comm,mul_smul,kill,nsmul_zero,zero_add]
  have dn : N • s = 0 := by
    obtain ⟨a,rfl⟩ := d
    rw [mul_comm,mul_smul,kill,nsmul_zero]
  have eq := conjugate hx hy hn dn root e hu
  rw [fixs,e] at eq
  have a := mul_right_cancel₀ nz eq
  rw [pow_succ] at a
  have ne : r ≠ 0 := by intro z;rw [z,zero_pow hn.ne'] at root;exact zero_ne_one root
  have h : r^(m*k) = 1 := mul_right_cancel₀ ne (by rw [one_mul];exact a.symm)
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (hk.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr root)).symm.dvd_of_dvd_mul_right
    (orderOf_dvd_iff_pow_eq_one.mpr h)


/-- For odd residues one unit and one doubled unit suffice. -/
theorem odd_units (n j : ℕ) (hn : n ≠ 0) (hj : ¬ 2 ∣ j) :
    ∃ u v : ℕ, u.Coprime n ∧ v.Coprime n ∧ u + 2*v ≡ j [MOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,by simp,by simp,Nat.modEq_one⟩
  | prime_pow p k hp hk =>
    let b := j + 4*p^k
    have big : 4 ≤ b := by unfold b; omega
    have modb : b ≡ j [MOD p^k] := by simp [b,Nat.ModEq]
    by_cases h : p ∣ b-2
    · have no : ¬ p ∣ 2 := by
        intro d
        have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
        subst p
        unfold b at h
        omega
      refine ⟨b-4,2,hp.coprime_pow_of_not_dvd ?_,hp.coprime_pow_of_not_dvd no,?_⟩
      · intro d
        have e := Nat.dvd_sub h d
        rw [show b-2-(b-4)=2 by omega] at e
        exact no e
      rwa [show b-4+2*2=b by omega]
    refine ⟨b-2,1,hp.coprime_pow_of_not_dvd h,by simp,?_⟩
    rwa [show b-2+2*1=b by omega]
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,v,hu,hv,h⟩ := ia (by omega)
    obtain ⟨w,z,hw,hz,k⟩ := ib (by omega)
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co v z
    exact ⟨r,s,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,
      Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hv,sz.gcd_eq.trans hz⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(ru.add (sv.mul_left 2)).trans h,(rw'.add (sz.mul_left 2)).trans k⟩⟩

theorem promote (hx : Rational x) (eq : Deck 3 x y) {i : I} (nz : coeff x s i ≠ 0)
    {r : ℂ} (w : Wave x y 2 s r) : Wave x y 1 s r := by
  have v := Wave.base (y := y) i nz
  rwa [ratio,phase hx eq nz w,mul_div_cancel_right₀ _ nz] at v

/-- A torsion ratio at a fundamental frequency fixes every phase, even with
arbitrarily many gaps, provided the doubled frequency is active too. -/
theorem even_powers (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {i l : I} (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0)
    (hm : 0 < m) (even : 2 ∣ m) (kill : m • s = 0)
    (tors : ∃ k : ℕ, 0 < k ∧ ratio x y s i ^ k = 1) (j : ℕ) :
    Wave x y 2 (j • s) (ratio x y s i ^ j) := by
  let r := ratio x y s i
  obtain ⟨k,hk,e⟩ := tors
  have root : r^m = 1 := even_descend hx hy ns (Nat.mul_pos hk hm) (dvd_mul_left m k)
    kill even (by rw [pow_mul,show r^k=1 from e,one_pow]) (div_mul_cancel₀ _ ns).symm
  have unit (u : ℕ) (hu : u.Coprime m) : Wave x y 1 (u • s) (r ^ u) := by
    have live := survives hx hm kill ns hu
    have w := Wave.base (y := y) i live
    have f := conjugate hx hy hm kill root (div_mul_cancel₀ _ ns).symm hu
    rw [ratio,f,mul_div_cancel_right₀ _ live] at w
    exact w
  have close (b : ℕ) (hb : b ≡ j [MOD m]) (w : Wave x y 2 (b • s) (r^b)) :
      Wave x y 2 (j • s) (r^j) := by
    have e' : r^b = r^j := by
      rw [← pow_mod_orderOf r b,← pow_mod_orderOf r j]
      exact congrArg (fun n : ℕ => r^n) (hb.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr root))
    rwa [nsmul_eq_nsmul_iff_modEq.mpr
      (hb.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)),e'] at w
  by_cases h : 2 ∣ j
  · obtain ⟨u,v,hu,hv,he⟩ := two_units m (j/2) hm.ne'
    rw [Nat.mul_div_cancel' h] at he
    apply close _ he
    rw [add_smul,pow_add]
    exact (unit u hu).mul (unit v hv)
  obtain ⟨u,v,hu,hv,he⟩ := odd_units m j hm.ne' h
  have live := survives hx hm (show m • (2 • s) = 0 by rw [smul_comm,kill,nsmul_zero]) n2 hv
  rw [smul_comm] at live
  apply close _ he
  rw [add_smul,mul_smul,pow_add,mul_comm 2 v,pow_mul]
  refine (unit u hu).mul (promote hx eq live ?_)
  rw [two_nsmul,sq]
  exact (unit v hv).mul (unit v hv)

assert_kernel_only even_powers
end
end TetraStereo.Four.Law.Spectral.Binary
