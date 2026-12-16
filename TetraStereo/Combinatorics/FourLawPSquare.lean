import TetraStereo.Combinatorics.FourLawPSlide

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

variable {s : AddChar G ℂ}

def Quadratic (x y : G → I → ℂ) : Prop :=
  ∀ (s : AddChar G ℂ) (i : I), coeff x s i ≠ 0 →
    ∀ j : ℕ, Wave x y 2 (j • s) (ratio x y s i ^ j)

omit [Fintype G] in
theorem Wave.identity : Wave x y 2 0 1 := by
  simp only [Wave,AddChar.zero_apply,mul_one]
  exact (Probe.scalar _).raise (by decide)

theorem Wave.once (i : I) (h : coeff x s i ≠ 0) :
    Wave x y 2 (1 • s) (ratio x y s i ^ 1) := by
  rw [one_smul,pow_one]
  exact Probe.raise (Wave.base i h) (by decide)

theorem Wave.twice (i : I) (h : coeff x s i ≠ 0) :
    Wave x y 2 (2 • s) (ratio x y s i ^ 2) := by
  rw [two_smul,pow_two]
  exact (Wave.base i h).mul (Wave.base i h)

theorem odd_quadratic (hx : Rational x) (eq : Deck k x y) (hk : 4 ≤ k)
    (odd : Odd (Fintype.card G)) : Quadratic x y := by
  intro s i h j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [zero_nsmul,pow_zero]; exact Wave.identity
    | succ j =>
      by_cases e : j%3 = 1
      · have w := Wave.slide hx eq hk i h (Wave.twice i h)
          (ih (j-1) (by omega)) (slide_pair _ _ _ odd (.inr rfl) (.inr ⟨rfl,by omega⟩))
        rwa [show j-1+2 = j+1 by omega] at w
      exact Wave.slide hx eq hk i h (Wave.once i h) (ih j (by omega))
        (slide_pair _ _ _ odd (.inl rfl) (.inl ⟨rfl,e⟩))

theorem binary_quadratic (hx : Rational x) (eq : Deck k x y) (hk : 4 ≤ k)
    {m : ℕ} (card : Fintype.card G = 2^m) : Quadratic x y := by
  intro s i h j
  have even (u : ℕ) : Wave x y 2 ((2*u) • s) (ratio x y s i ^ (2*u)) := by
    induction u with
    | zero => rw [Nat.mul_zero,zero_nsmul,pow_zero];exact Wave.identity
    | succ u ih =>
      rw [Nat.mul_succ]
      refine Wave.slide hx eq hk i h (Wave.twice i h) ih ?_
      rw [card]
      have co (v : ℕ) : (2*v+1).Coprime (2^m) :=
        Nat.prime_two.coprime_pow_of_not_dvd (by omega)
      have div : 2^m ∣ 2*(2^m) := dvd_mul_left _ _
      refine ⟨2*u+1,2*(2^m)-1,co u,?_,?_,?_⟩
      · exact Nat.prime_two.coprime_pow_of_not_dvd (by have := Nat.two_pow_pos m;omega)
      · rw [show 2*u+1+2 = 2*(u+1)+1 by omega];exact co _
      rw [show 2*u+1+(2*(2^m)-1) = 2*u+2*(2^m) by have := Nat.two_pow_pos m;omega]
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
  rcases Nat.even_or_odd j with ⟨u,e⟩|⟨u,e⟩
  · rw [e,← two_mul]; exact even u
  rw [e]
  have co : (2*u+1).Coprime (Fintype.card G) := by
    rw [card]; exact Nat.prime_two.coprime_pow_of_not_dvd (by omega)
  have hz := hx.unit s i co h
  have w := (even u).mul (Wave.base i h)
  rw [← succ_nsmul,← pow_succ] at w
  have h' := Wave.base (y := y) i hz
  rw [w.compare h' (Wave.base i (hx.neg _ _ hz)) eq (by omega) (by omega)]
  exact Probe.raise h' (by decide)

assert_kernel_only odd_quadratic
assert_kernel_only binary_quadratic

end Spectral

end Law

end
end TetraStereo.Four
