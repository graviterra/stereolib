import TetraStereo.Combinatorics.FourLawRUCancelResidues

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}


/-- The multiplicative relation for live frequencies, allowing different channels. -/
theorem ratio_mul (hx : Rational x) (eq : Deck 3 x y) {i l k : I} {w : AddChar G ℂ}
    (ns : coeff x s i ≠ 0) (nt : coeff x t l ≠ 0) (nw : coeff x w k ≠ 0)
    (sum : s+t=w) : ratio x y w k = ratio x y s i * ratio x y t l := by
  have u := (Wave.base (y := y) i ns).mul (Wave.base l nt)
  rw [sum] at u
  exact (Wave.base k nw).compare u (Wave.base k (hx.neg _ _ nw)) eq (by decide) (by decide)

theorem ratio_double (hx : Rational x) (eq : Deck 3 x y) {i l : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0) :
    ratio x y (2 • s) l = ratio x y s i ^ 2 := by
  rw [sq]
  exact ratio_mul hx eq ns ns n2 (two_nsmul s).symm

/-- Any live odd multiple of three gives a fourth-power excess relation. -/
theorem odd_extra (hx : Rational x) (eq : Deck 3 x y) {i l k : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0)
    {v : ℕ} (odd : ¬ 2 ∣ v) (triple : 3 ∣ v) (nv : coeff x (v • s) k ≠ 0)
    (hm : 0 < m) (kill : m • s = 0) :
    ∃ n : ℕ, 0 < n ∧ ratio x y s i ^ n = 1 := by
  obtain ⟨d,hd,good⟩ := normalize_mode m v hm.ne'
  have hn (p : ℕ) (hp : p.Prime) (h : p ∣ v) : ¬ p ∣ 2 := by
    intro bad
    exact odd (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp bad) ▸ h)
  obtain ⟨a,ha,ea⟩ := minus_unit hm.ne' good 2 hn (by
    intro p hp h bad
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp bad
    exact h (e.symm ▸ triple))
  have hb := plus_unit good 2 hn (fun p hp _ h => hp.ne_one (Nat.eq_one_of_dvd_one h))
  refine orbit_torsion hx eq ns hm kill (by decide : 2 < 4) ha hb (fun u hu => ?_)
  have ku : m • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  have ns' := survives hx hm kill ns hu
  have n2' := survive_mul hx hm kill n2 hu
  have na := survives hx hm ku ns' ha
  have nb := survives hx hm ku ns' hb
  have nd := survive_mul hx hm ku (survive_mul hx hm kill nv hu) hd
  rw [← mul_smul v d] at nd
  have A := ratio_mul hx eq na nd n2' (by
    rw [← add_smul]
    exact nsmul_eq_nsmul_iff_modEq.mpr (ea.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ku)))
  have B := ratio_mul hx eq n2' nd nb (add_smul _ _ _).symm
  rw [B,show ratio x y (u • s) i ^ 4 = (ratio x y (u • s) i ^ 2)^2 by ring,
    ← ratio_double hx eq ns' n2',A]
  ring

/-- Any live multiple of four prime to three gives a sixth-power excess relation. -/
theorem even_extra (hx : Rational x) (eq : Deck 3 x y) {i l k : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0)
    {v : ℕ} (even : 2 ∣ v) (triple : ¬ 3 ∣ v) (nv : coeff x ((2*v) • s) k ≠ 0)
    (hm : 0 < m) (kill : m • s = 0) :
    ∃ n : ℕ, 0 < n ∧ ratio x y s i ^ n = 1 := by
  obtain ⟨d,hd,good⟩ := normalize_mode m v hm.ne'
  have hn (p : ℕ) (hp : p.Prime) (h : p ∣ v) : ¬ p ∣ 3 := by
    intro bad
    exact triple (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp bad) ▸ h)
  have h2 (p : ℕ) (hp : p.Prime) (h : ¬p ∣ v) : ¬ p ∣ 2 := by
    intro bad
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp bad
    exact h (e.symm ▸ even)
  obtain ⟨a,ha,ea⟩ := minus_unit hm.ne' good 3 hn (by
    intro p hp h bad
    exact h2 p hp h (hp.dvd_of_dvd_pow (show p ∣ 2^2 from bad)))
  obtain ⟨c,hc,ec⟩ := minus_unit hm.ne' good 1
    (fun p hp _ h => hp.ne_one (Nat.eq_one_of_dvd_one h)) h2
  have hb := plus_unit good 3 hn h2
  refine orbit_torsion hx eq ns hm kill (by decide : 2 < 6) ha hb (fun u hu => ?_)
  have ku : m • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  have ns' := survives hx hm kill ns hu
  have n2' := survive_mul hx hm kill n2 hu
  have na := survives hx hm ku ns' ha
  have nb := survives hx hm ku ns' hb
  have nc := survives hx hm ku ns' hc
  have n2c := survive_mul hx hm ku n2' hc
  have nd := survive_mul hx hm ku (survive_mul hx hm kill nv hu) hd
  rw [← mul_smul (2*v) d,mul_assoc,mul_smul 2 (v*d)] at nd
  have horder := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ku
  have EA : a • u • s + (v*d) • u • s = 3 • u • s := by
    rw [← add_smul]; exact nsmul_eq_nsmul_iff_modEq.mpr (ea.of_dvd horder)
  have EC : c • u • s + (v*d) • u • s = u • s := by
    rw [← add_smul,nsmul_eq_nsmul_iff_modEq.mpr (ec.of_dvd horder),one_smul]
  have A := ratio_mul hx eq n2' nc na (by
    apply add_right_cancel (b := (v*d) • u • s)
    rw [add_assoc,EC,EA,← succ_nsmul])
  have B := ratio_mul hx eq na nd nb (by
    rw [two_nsmul,← add_assoc,EA,add_smul])
  have C := ratio_mul hx eq n2c nd n2' (by simp only [two_nsmul]; rw [add_add_add_comm,EC])
  rw [ratio_double hx eq nc n2c] at C
  rw [B,A,show ratio x y (u • s) i ^ 6 = (ratio x y (u • s) i ^ 2)^3 by ring,
    ← ratio_double hx eq ns' n2',C]
  ring

assert_kernel_only odd_extra
assert_kernel_only even_extra
end
end TetraStereo.Four.Law.Spectral.Binary
