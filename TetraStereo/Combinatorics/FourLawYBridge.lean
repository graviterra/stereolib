import TetraStereo.Combinatorics.FourLawYStride

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

/-- For m odd, (m+1)s is an even multiple. Its desired phase first
appears in three factors. Matching it against two costs five. -/
theorem bridge (card : Fintype.card G = 2^a*m) (odd : Odd m)
    (hx : Rational x) (eq : Deck 5 x y) (i : I) (h : coeff x s i ≠ 0)
    {c : ℂ} (pw : Powers x y (m • s) c) :
    Powers x y ((m+1) • s) (c*ratio x y s i) := by
  let d := ratio x y s i
  have b := Wave.base (y := y) i h
  have first : Wave x y 2 ((1*(m+1)) • s) ((c*d)^1) := by
    rw [one_mul,pow_one]
    have w := (pw 1).mul b
    rw [one_smul,pow_one,← succ_nsmul] at w
    obtain ⟨j,hj⟩ : Even (m+1) := by obtain ⟨k,hk⟩ := odd;exact ⟨k+1,by omega⟩
    obtain ⟨_,u⟩ := Wave.even (y := y) hx i h j
    obtain ⟨_,v⟩ := Wave.even (y := y) hx i (hx.neg _ _ h) j
    rw [two_mul,← hj] at u
    rw [two_mul,← hj,show (m+1) • -s = -((m+1) • s) by ext u; simp] at v
    change Wave x y 2 _ (c*ratio x y s i)
    rw [w.compare u v eq (by decide) (by decide)]
    exact u
  have second : Wave x y 2 ((2*(m+1)) • s) ((c*d)^2) := by
    have co : (2*m+1).Coprime (Fintype.card G) := by
      rw [card,Nat.coprime_mul_iff_right]
      refine ⟨Nat.prime_two.coprime_pow_of_not_dvd (by omega),?_⟩
      rw [add_comm,Nat.coprime_add_mul_right_left];simp
    have nz := hx.unit s i co h
    have w := (pw 2).mul b
    rw [← mul_smul,← succ_nsmul] at w
    have f := Wave.base (y := y) i nz
    have e := w.compare f (Wave.base i (hx.neg _ _ nz)) eq (by decide) (by decide)
    have out := f.mul b
    rw [← succ_nsmul,← e,show 2*m+1+1=2*(m+1) by omega] at out
    rw [mul_pow,pow_two d,← mul_assoc]
    exact out
  intro j
  rw [← mul_smul]
  change Wave x y 2 _ ((c*d)^j)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [zero_mul,zero_nsmul,pow_zero]; exact Wave.identity
    | succ j =>
      by_cases e : j%3 = 1
      · have w := advance hx eq i h second (ih (j-1) (by omega))
          (by rw [card];exact units _ odd _ _ (.inr rfl) (.inr ⟨rfl,by omega⟩))
        rwa [show j-1+2 = j+1 by omega] at w
      exact advance hx eq i h first (ih j (by omega))
        (by rw [card];exact units _ odd _ _ (.inl rfl) (.inl ⟨rfl,e⟩))

assert_kernel_only bridge

end
end TetraStereo.Four.Law.Spectral.Split
