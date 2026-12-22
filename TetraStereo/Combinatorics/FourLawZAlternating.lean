import TetraStereo.Combinatorics.FourLawZDyadic

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

open Polynomial

theorem vanished (hx : Rational x) (hn : 0 < m) (kill : m • s = 0)
    {i : I} (zero : coeff x s i = 0) {u : ℕ} (hu : u.Coprime m) :
    coeff x (u • s) i = 0 := by
  haveI : NeZero m := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z m :=
    ⟨_,Complex.isPrimitiveRoot_exp m hn.ne'⟩
  obtain ⟨P,hP⟩ := represent hn kill hζ hx i
  have e := Mirror.transfer (P := P) (Q := 0) hn hζ (by
    rw [map_zero,← pow_one ζ,hP,one_smul,zero]) hu
  rwa [map_zero,hP] at e

omit [Fintype G] in
theorem fourth {d : G} (hd : s d ^ 2 = -1) {j : ℕ} (h : ¬ ∃ b : ℕ, Odd b ∧ j=2*b) :
    (j • s) d = 1 ∨ (j • s) d ^ 2 = -1 := by
  rw [AddChar.nsmul_apply]
  rcases Nat.even_or_odd j with ⟨b,hb⟩|⟨b,hb⟩
  · have even : Even b := Nat.not_odd_iff_even.mp (fun q => h ⟨b,q,by omega⟩)
    left
    rw [show j = 2*b by omega,pow_mul,hd,even.neg_one_pow]
  right
  rw [pow_right_comm,hd,hb,pow_succ,pow_mul]
  norm_num

theorem alternative {d g : G} (hg : Generated g) (hx : Rational x)
    (dy : orderOf (s g) = 2^a) (cover : ∀ n, Orders x g n → n ∣ orderOf (s g))
    (hd : s d ^ 2 = -1) (absent : ∀ l, coeff x (2 • s) l = 0)
    {i : I} (nz : coeff x t i ≠ 0) : t d = 1 ∨ t d ^ 2 = -1 := by
  obtain ⟨j,rfl⟩ := multiple hg (cover _ ⟨t,i,nz,rfl⟩)
  apply fourth hd
  rintro ⟨b,odd,rfl⟩
  have kill : (2^a : ℕ) • (2 • s) = 0 := by
    rw [smul_comm,← dy,period hg s,nsmul_zero]
  rw [mul_comm,mul_smul] at nz
  exact nz (vanished hx (by positivity) kill (absent i)
    (Nat.prime_two.coprime_pow_of_not_dvd (by obtain ⟨c,hc⟩ := odd;omega)))

theorem alternate {d : G} (x : G → I → ℂ) (i : I)
    (h : ∀ t : AddChar G ℂ, coeff x t i ≠ 0 → t d = 1 ∨ t d ^ 2 = -1) :
    x 0 i + x (-(2 • d)) i = x (-d) i + x (-(3 • d)) i := by
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [mul_add,mul_add,← inversion,← inversion,← inversion,← inversion,← sum_add_distrib,
      ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [neg_zero,neg_neg,AddChar.map_zero_eq_one,AddChar.map_nsmul_eq_pow]
  by_cases nz : coeff x t i = 0
  · simp [nz]
  rcases h t nz with a|a
  · simp [a]
  rw [show t d^3 = t d^2 * t d by ring,a]
  ring

assert_kernel_only alternate
assert_kernel_only alternative

end
end TetraStereo.Four.Law.Spectral.Binary
