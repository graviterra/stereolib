import TetraStereo.Combinatorics.UniversalMolClarLoopStarBound

/-! # Sharp global Pauli sensitivity of the three-matching circle

The three- and four-site words attain the largest possible change
of any single Pauli expectation, even allowing arbitrarily long words.
Y parity selects the coordinate. This bound concerns individual Pauli
expectations and does not constrain general measurements or estimators.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I} {i : I} {u v : ℂ}

def gap (P Q R : Perm I) (u v : ℂ) (w : Quantum.Word (Sites I)) :=
  ‖signal P Q R u w - signal P Q R v w‖

def gain (P Q R : Perm I) (w : Quantum.Word (Sites I)) := 2 * ‖cross P Q R w‖ / mass P Q R

theorem Coincident.gain_le (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    gain P Q R w ≤ slope P Q R := by
  apply div_le_div_of_nonneg_right _ (mass_pos P Q R).le
  calc
    _ ≤ 2 * (2 * overlap P Q) := mul_le_mul_of_nonneg_left (h.cross_bound w) (by norm_num)
    _ = _ := by ring

theorem cross_conj (P Q R : Perm I) (w : Quantum.Word (Sites I)) :
    conj (cross P Q R w) = (-1 : ℂ) ^ occurs Y w * cross P Q R w := by
  simp only [cross,form,residual,map_sum,map_mul,map_sub,bond_real,matrix_conj,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem even_gap (P Q R : Perm I) (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word (Sites I)} (h : Even (occurs Y w)) :
    gap P Q R u v w = gain P Q R w * |u.re - v.re| := by
  rw [gap,signal_sub P Q R hu hv,map_mul,cross_conj,h.neg_one_pow,one_mul,← add_mul,
    Complex.add_conj,Complex.sub_re,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mass_pos P Q R),abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),gain]
  ring

theorem odd_gap (P Q R : Perm I) (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word (Sites I)} (h : Odd (occurs Y w)) :
    gap P Q R u v w = gain P Q R w * |u.im - v.im| := by
  rw [gap,signal_sub P Q R hu hv,map_mul,cross_conj,h.neg_one_pow,neg_one_mul,mul_neg,
    ← sub_eq_add_neg,← sub_mul,Complex.sub_conj,Complex.sub_im,norm_div,norm_mul,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mass_pos P Q R),abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),gain]
  ring

theorem Fork.xyz_gap (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    gap P Q R u v (test P Q R i false) = slope P Q R * |u.im - v.im| := by
  rw [gap,f.xyz_sub hu hv,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (slope_pos P Q R)]

theorem Fork.xxzz_gap (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    gap P Q R u v (test P Q R i true) = slope P Q R * |u.re - v.re| := by
  rw [gap,f.xxzz_sub hu hv,norm_mul,norm_neg,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (slope_pos P Q R)]

theorem Fork.even_optimal (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word (Sites I)} (h : Even (occurs Y w)) :
    gap P Q R u v w ≤ gap P Q R u v (test P Q R i true) := by
  rw [even_gap P Q R hu hv h,f.xxzz_gap hu hv]
  exact mul_le_mul_of_nonneg_right (f.collide.gain_le _) (abs_nonneg _)

theorem Fork.odd_optimal (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word (Sites I)} (h : Odd (occurs Y w)) :
    gap P Q R u v w ≤ gap P Q R u v (test P Q R i false) := by
  rw [odd_gap P Q R hu hv h,f.xyz_gap hu hv]
  exact mul_le_mul_of_nonneg_right (f.collide.gain_le _) (abs_nonneg _)

theorem Fork.optimal (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1)
    (w : Quantum.Word (Sites I)) :
    gap P Q R u v w ≤ max (gap P Q R u v (test P Q R i false))
      (gap P Q R u v (test P Q R i true)) := by
  rcases Nat.even_or_odd (occurs Y w) with h|h
  · exact (f.even_optimal hu hv h).trans (le_max_right _ _)
  exact (f.odd_optimal hu hv h).trans (le_max_left _ _)

theorem Fork.maximum (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    IsGreatest (Set.range (gap P Q R u v))
      (slope P Q R * max |u.im - v.im| |u.re - v.re|) := by
  rw [mul_max_of_nonneg _ _ (slope_pos P Q R).le,← f.xyz_gap hu hv,← f.xxzz_gap hu hv]
  refine ⟨?_,?_⟩
  · rcases le_total (gap P Q R u v (test P Q R i false))
        (gap P Q R u v (test P Q R i true)) with h|h
    · exact ⟨_,(max_eq_right h).symm⟩
    · exact ⟨_,(max_eq_left h).symm⟩
  · rintro _ ⟨w,rfl⟩
    exact f.optimal hu hv w

assert_kernel_only Fork.even_optimal
assert_kernel_only Fork.odd_optimal
assert_kernel_only Fork.optimal
assert_kernel_only Fork.maximum
end
end TetraStereo.Clar.Star
