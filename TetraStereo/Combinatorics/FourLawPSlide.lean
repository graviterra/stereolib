import TetraStereo.Combinatorics.FourLawPAvoid

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

variable {s t : AddChar G ℂ} {c e : ℂ}

theorem Wave.compare (u : Wave x y k s c) (v : Wave x y l s e)
    {b : ℂ} {d r : ℕ} (w : Wave x y d (-s) b)
    (eq : Deck r x y) (hk : k+d ≤ r) (hl : l+d ≤ r) : c = e := by
  have m := u.mul w
  have n := v.mul w
  rw [add_neg_cancel] at m n
  have a := m.closed eq hk
  have h : b ≠ 0 := right_ne_zero_of_mul (by rw [a];exact one_ne_zero)
  exact mul_right_cancel₀ h (a.trans (n.closed eq hl).symm)

theorem Wave.inverse_pair (hx : Rational x) (s t : AddChar G ℂ) (i : I)
    (hs : coeff x s i ≠ 0) (ht : coeff x t i ≠ 0) :
    ∃ c, Wave x y 2 (-(s+t)) c := by
  rw [neg_add]
  exact ⟨_,(Wave.base i (hx.neg _ _ hs)).mul (Wave.base i (hx.neg _ _ ht))⟩

/-- Replace just one of the two summands. Two single copies of the base
frequency may be added at once, keeping both comparisons within degree four. -/
theorem Wave.slide (hx : Rational x) (eq : Deck k x y) (hk : 4 ≤ k)
    (i : I) (h : coeff x s i ≠ 0) {j δ : ℕ}
    (step : Wave x y 2 (δ • s) (ratio x y s i ^ δ))
    (ih : Wave x y 2 (j • s) (ratio x y s i ^ j))
    (units : ∃ u v : ℕ, u.Coprime (Fintype.card G) ∧ v.Coprime (Fintype.card G) ∧
        (u+δ).Coprime (Fintype.card G) ∧ u+v ≡ j [MOD Fintype.card G]) :
    Wave x y 2 ((j+δ) • s) (ratio x y s i ^ (j+δ)) := by
  obtain ⟨u,v,hu,hv,hu',hj⟩ := units
  have nu := hx.unit s i hu h
  have nv := hx.unit s i hv h
  have nu' := hx.unit s i hu' h
  have f : u • s + v • s = j • s := by
    rw [← add_smul]
    ext a
    simp only [AddChar.nsmul_apply,← s.map_nsmul_eq_pow]
    exact congrArg s (nsmul_eq_nsmul_iff_modEq.mpr (hj.of_dvd addOrderOf_dvd_card))
  have a := Wave.base (y := y) i nu
  have b := Wave.base (y := y) i nv
  have a' := Wave.base (y := y) i nu'
  obtain ⟨_,bw⟩ := Wave.inverse_pair (y := y) hx _ _ i nu nv
  rw [← f] at ih
  have e1 := ih.compare (a.mul b) bw eq (by omega) (by omega)
  have ab := a.mul step
  rw [← add_smul] at ab
  have e2 := ab.compare a' (Wave.base i (hx.neg _ _ nu')) eq (by omega) (by omega)
  have out := a'.mul b
  rw [← add_smul,add_right_comm,add_smul (u+v),add_smul u v,f,← add_smul] at out
  rw [pow_add,e1,mul_right_comm, e2]
  exact out

assert_kernel_only Wave.slide

end Spectral

end Law

end
end TetraStereo.Four
