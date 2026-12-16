import TetraStereo.Combinatorics.FourLawFUnits

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

def Wave (x y : G → I → ℂ) (k : ℕ) (s : AddChar G ℂ) (c : ℂ) :=
  Probe x y k (fun a => s (-a)) (fun a => s (-a) * c)

variable {s t : AddChar G ℂ} {c e : ℂ}
omit [Fintype G] in
theorem Wave.mul (h : Wave x y k s c) (g : Wave x y l t e) :
    Wave x y (k+l) (s+t) (c*e) := by
  unfold Wave at *
  convert h.mul g using 1
  funext a
  simp only [AddChar.add_apply]; ring

theorem Wave.normalize (L : List (AddChar G ℂ × I)) (h : spectrum x L ≠ 0) :
    Wave x y L.length (modes L) (spectrum y L / spectrum x L) := by
  have p := (fourier_list (x := x) (y := y) L).mul (Probe.scalar (spectrum x L)⁻¹)
  unfold Wave
  convert p using 1
  · funext a; rw [mul_assoc,mul_inv_cancel₀ h,mul_one]
  · funext a; rw [div_eq_mul_inv,mul_assoc]

theorem Wave.closed (h : Wave x y k 0 c) (eq : Deck l x y) (le : k ≤ l) : c = 1 := by
  have a := ((show Probe x y k _ _ from h).raise le).total eq
  simp only [AddChar.zero_apply,one_mul,sum_const,card_univ,nsmul_eq_mul] at a
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0) a.symm

def ratio (x y : G → I → ℂ) (s : AddChar G ℂ) (i : I) := coeff y s i / coeff x s i

theorem Wave.base (i : I) (h : coeff x s i ≠ 0) : Wave x y 1 s (ratio x y s i) := by
  simpa [modes,spectrum,ratio] using
    Wave.normalize (y := y) (x := x) [(s,i)] (by simpa [spectrum])

theorem Wave.even (hx : Rational x) (i : I) (h : coeff x s i ≠ 0) (j : ℕ) :
    ∃ c, Wave x y 2 ((2*j) • s) c := by
  obtain ⟨L,l,hm,hn⟩ := hx.even s i h j
  have z := Wave.normalize (y := y) L hn
  rw [l,hm] at z
  exact ⟨_,z⟩

theorem Wave.pair (hx : Rational x) (eq : Deck k x y) (hk : 6 ≤ k)
    (i : I) (h : coeff x s i ≠ 0) (j : ℕ) :
    Wave x y 2 ((2*j) • s) (ratio x y s i ^ (2*j)) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,zero_nsmul,pow_zero]; simp only [Wave,AddChar.zero_apply,mul_one]
    exact (Probe.scalar _).raise (by decide)
  | succ j ih =>
    obtain ⟨a,ha⟩ := Wave.even (y := y) hx i h (j+1)
    obtain ⟨b,hb⟩ := Wave.even (y := y) hx i (hx.neg _ _ h) (j+1)
    rw [show (2*(j+1)) • -s = -((2*(j+1)) • s) by ext a; simp] at hb
    have u := ha.mul hb
    rw [add_neg_cancel] at u
    have ab := u.closed eq (by omega)
    have ne : b ≠ 0 := right_ne_zero_of_mul (by rw [ab];exact one_ne_zero)
    have w := Wave.base (y := y) i h
    have w' := ih.mul (w.mul w)
    rw [← two_smul ℕ s,← add_smul,← pow_two,← pow_add,← Nat.mul_succ] at w'
    have v := w'.mul hb
    rw [add_neg_cancel] at v
    rw [mul_right_cancel₀ ne ((v.closed eq (by omega)).trans ab.symm)]
    exact ha

theorem Wave.all (hx : Rational x) (eq : Deck k x y) (hk : 6 ≤ k)
    (i : I) (h : coeff x s i ≠ 0) (j : ℕ) :
    Wave x y 3 (j • s) (ratio x y s i ^ j) := by
  have a := Wave.pair hx eq hk i h (j/2)
  rcases Nat.even_or_odd j with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show 2*(j/2) = j by omega] at a
    exact Probe.raise a (by decide)
  have w := a.mul (Wave.base i h)
  rw [show j/2 = n by omega,← succ_nsmul,← pow_succ,← hn] at w
  exact w

assert_kernel_only Wave.all

end Spectral

end Law

end
end TetraStereo.Four
