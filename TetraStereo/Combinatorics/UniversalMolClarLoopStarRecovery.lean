import TetraStereo.Combinatorics.UniversalMolClarLoopStarTransition

/-! # The two coordinates of the phase at every differing edge

The sign convention uses the Y matrix with upper off-diagonal −i.
The imaginary reading needs no offset. Subtracting the known
reading at i for the four-spin test cancels any real offset.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I} {i : I} {u v : ℂ}

def slope (P Q R : Perm I) := 4 * overlap P Q / mass P Q R

theorem slope_pos (P Q R : Perm I) : 0 < slope P Q R :=
  div_pos (mul_pos (by norm_num) (overlap_pos P Q)) (mass_pos P Q R)

theorem slope_ne (P Q R : Perm I) : (slope P Q R : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (slope_pos P Q R).ne'

theorem Fork.xyz_sub (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    signal P Q R u (test P Q R i false) - signal P Q R v (test P Q R i false) =
      (slope P Q R : ℂ) * ((u.im : ℂ) - v.im) := by
  rw [signal_sub P Q R hu hv,f.cross_eq,slope,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,div_mul_eq_mul_div]
  congr 1
  apply Complex.ext <;> simp [factor,Complex.mul_re,Complex.mul_im]
  ring

theorem Fork.xxzz_sub (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    signal P Q R u (test P Q R i true) - signal P Q R v (test P Q R i true) =
      -(slope P Q R : ℂ) * ((u.re : ℂ) - v.re) := by
  rw [signal_sub P Q R hu hv,f.cross_eq,slope,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,← neg_div,div_mul_eq_mul_div]
  congr 1
  apply Complex.ext <;> simp [factor,Complex.mul_re,Complex.mul_im] <;> ring

theorem Fork.xyz_iff (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    signal P Q R u (test P Q R i false) = signal P Q R v (test P Q R i false) ↔
      u.im = v.im := by
  rw [← sub_eq_zero,f.xyz_sub hu hv,mul_eq_zero,or_iff_right (slope_ne P Q R),
    sub_eq_zero,Complex.ofReal_inj]

theorem Fork.xxzz_iff (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    signal P Q R u (test P Q R i true) = signal P Q R v (test P Q R i true) ↔
      u.re = v.re := by
  rw [← sub_eq_zero,f.xxzz_sub hu hv,mul_eq_zero,or_iff_right (neg_ne_zero.mpr (slope_ne P Q R)),
    sub_eq_zero,Complex.ofReal_inj]

theorem Fork.pair_iff (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    (signal P Q R u (test P Q R i false) = signal P Q R v (test P Q R i false) ∧
     signal P Q R u (test P Q R i true) = signal P Q R v (test P Q R i true)) ↔ u = v := by
  rw [f.xyz_iff hu hv,f.xxzz_iff hu hv,and_comm,Complex.ext_iff]

theorem Fork.xxzz (f : Fork P Q R i) (hu : u * conj u = 1) :
    signal P Q R u (test P Q R i true) =
      signal P Q R Complex.I (test P Q R i true) - (slope P Q R : ℂ) * u.re := by
  have e := f.xxzz_sub hu (v := Complex.I) (by simp)
  rw [Complex.I_re,Complex.ofReal_zero,sub_zero] at e
  linear_combination e

theorem Fork.xyz_base (f : Fork P Q R i) :
    signal P Q R 1 (test P Q R i false) = 0 := by
  let w := test P Q R i false
  have e (x : Bits I) : conj (coeff w x) = -coeff w x := by
    rw [show w = test P Q R i false from rfl,f.value]
    cases x (.inr i) <;> cases x (.inl (R i)) <;> simp [sign]
  have r : conj (signal P Q R 1 w) = signal P Q R 1 w :=
    Complex.conj_eq_iff_re.mpr (moments (prep P Q R 1) w)
  have h : conj (signal P Q R 1 w) = -signal P Q R 1 w := by
    rw [signal,prep,read_scale,read_vector,form_pauli]
    simp only [map_sum,map_mul,Complex.conj_ofReal,raw_real,map_one,e,mul_neg,sum_neg_distrib]
  change signal P Q R 1 w = 0
  linear_combination (h - r) / 2

theorem Fork.xyz (f : Fork P Q R i) (hu : u * conj u = 1) :
    signal P Q R u (test P Q R i false) = (slope P Q R : ℂ) * u.im := by
  have e := f.xyz_sub hu (v := 1) (by simp)
  rwa [f.xyz_base,sub_zero,Complex.one_im,Complex.ofReal_zero,sub_zero] at e

assert_kernel_only slope_pos
assert_kernel_only Fork.xyz
assert_kernel_only Fork.xxzz
assert_kernel_only Fork.pair_iff
end
end TetraStereo.Clar.Star
