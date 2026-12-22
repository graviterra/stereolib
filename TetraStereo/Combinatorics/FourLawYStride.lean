import TetraStereo.Combinatorics.FourLawYDyadic

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

/-- Lift the odd-order sliding argument to a stride m+1. -/
theorem units (a : ℕ) (odd : Odd m) (j δ : ℕ)
    (hd : δ = 1 ∨ δ = 2) (ok : (δ = 1 ∧ j%3 ≠ 1) ∨ (δ = 2 ∧ j%3 ≠ 2)) :
    ∃ u v : ℕ, u.Coprime (2^a*m) ∧ v.Coprime (2^a*m) ∧
        (u+δ*(m+1)).Coprime (2^a*m) ∧ u+v ≡ j*(m+1) [MOD 2^a*m] := by
  have co : Nat.Coprime (2^a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨i,h⟩ := odd; omega)).pow_left a
  obtain ⟨w,z,hw,hz,hwp,g⟩ := slide_pair m j δ odd hd ok
  let n := j*(m+1)
  let q := n+2*(2^a)-1
  obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co 1 w
  obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co q z
  have ev (k : ℕ) : Even (k*(m+1)) := by
    obtain ⟨i,h⟩ := odd
    exact (show Even (m+1) from ⟨i+1,by omega⟩).mul_left k
  have lt := Nat.two_pow_pos a
  have hq : q.Coprime (2^a) := Nat.prime_two.coprime_pow_of_not_dvd (by
    obtain ⟨i,hi⟩ := ev j; unfold q n; omega)
  have hd' : (1+δ*(m+1)).Coprime (2^a) := Nat.prime_two.coprime_pow_of_not_dvd (by
    obtain ⟨i,hi⟩ := ev δ; omega)
  have mm (k : ℕ) : k*(m+1) ≡ k [MOD m] := by simp [mul_add,Nat.ModEq]
  refine ⟨r,s,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans (by simp),rw'.gcd_eq.trans hw⟩,
    Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hq,sz.gcd_eq.trans hz⟩,
    Nat.coprime_mul_iff_right.mpr
      ⟨(ru.add_right _).gcd_eq.trans hd',(rw'.add (mm δ)).gcd_eq.trans hwp⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(ru.add sv).trans ?_,(rw'.add sz).trans (g.trans (mm j).symm)⟩⟩
  rw [show 1+q = j*(m+1)+2*(2^a) by unfold q n;omega]
  simp [Nat.ModEq]

theorem advance (hx : Rational x) (eq : Deck 5 x y)
    (i : I) (h : coeff x s i ≠ 0) {j δ r : ℕ} {c : ℂ}
    (step : Wave x y 2 ((δ*r) • s) (c ^ δ))
    (ih : Wave x y 2 ((j*r) • s) (c ^ j))
    (units : ∃ u v : ℕ, u.Coprime (Fintype.card G) ∧ v.Coprime (Fintype.card G) ∧
        (u+δ*r).Coprime (Fintype.card G) ∧ u+v ≡ j*r [MOD Fintype.card G]) :
    Wave x y 2 (((j+δ)*r) • s) (c ^ (j+δ)) := by
  obtain ⟨u,v,hu,hv,hu',hj⟩ := units
  have nu := hx.unit s i hu h
  have nv := hx.unit s i hv h
  have nu' := hx.unit s i hu' h
  have f : u • s + v • s = (j*r) • s := by
    rw [← add_smul]
    ext a
    simp only [AddChar.nsmul_apply,← s.map_nsmul_eq_pow]
    exact congrArg s (nsmul_eq_nsmul_iff_modEq.mpr (hj.of_dvd addOrderOf_dvd_card))
  have a := Wave.base (y := y) i nu
  have b := Wave.base (y := y) i nv
  have a' := Wave.base (y := y) i nu'
  obtain ⟨_,bw⟩ := Wave.inverse_pair (y := y) hx _ _ i nu nv
  rw [← f] at ih
  have e1 := ih.compare (a.mul b) bw eq (by decide) (by decide)
  have ab := a.mul step
  rw [← add_smul] at ab
  have e2 := ab.compare a' (Wave.base i (hx.neg _ _ nu')) eq (by decide) (by decide)
  have out := a'.mul b
  rw [← add_smul,add_right_comm,add_smul (u+v),add_smul u v,f,← add_smul] at out
  rw [add_mul,pow_add,e1,mul_right_comm, e2]
  exact out


assert_kernel_only units
assert_kernel_only advance

end
end TetraStereo.Four.Law.Spectral.Split
