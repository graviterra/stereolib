import TetraStereo.Combinatorics.UniversalRingBoundaryHarmonicModes
import Mathlib.Analysis.Fourier.ZMod

/-!
# Reversing two real signals with one cyclic registration

The sum is even and the difference is odd when the signals exchange
under a reversal. Packing these as real and imaginary parts makes the
exchange exactly complex conjugation, even at zero amplitudes.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Scan
open ZMod AddChar Harmonic
noncomputable section

variable {n : ℕ} [NeZero n]

def freq (l : ZMod n) : ℂ := stdAddChar (-l)

theorem freq_pow (l : ZMod n) : freq l ^ n = 1 := by
  rw [freq, ← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero_eq_one]

def rev (k : ZMod n) (f : ZMod n → ℂ) (j : ZMod n) := star (f (k-j))

theorem transform (k : Fin n) (f : ZMod n → ℂ) (l : ZMod n) :
    dft (rev (k.val : ZMod n) f) l = freq l ^ k.val * star (dft f l) := by
  have hr : 0 < ringChar (ZMod n) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos n
  rw [dft_apply, dft_apply, Complex.star_def, map_sum, Finset.mul_sum, freq,
    ← map_nsmul_eq_pow, nsmul_eq_mul]
  let u := (k.val : ZMod n)
  let e : Equiv.Perm (ZMod n) := ⟨(u - ·), (u - ·), sub_sub_cancel u, sub_sub_cancel u⟩
  apply Fintype.sum_equiv e
  intro j
  change stdAddChar (-(j*l)) * star (f (u-j)) =
    stdAddChar (u * -l) * (starRingEnd ℂ) (stdAddChar (-((u-j)*l)) * f (u-j))
  simp only [map_mul (starRingEnd ℂ), starComp_apply hr, inv_apply, neg_neg]
  rw [← mul_assoc, ← map_add_eq_mul,
    show u * -l + (u-j)*l = -(j*l) by ring]
  rfl

theorem rev_iff (k : Fin n) (f : ZMod n → ℂ) :
    rev (k.val : ZMod n) f = f ↔ ∀ l, Fits (freq l) (dft f l) k.val := by
  have eq : dft (rev (k.val : ZMod n) f) = dft f ↔ rev (k.val : ZMod n) f = f :=
    dft.injective.eq_iff
  rw [← eq, funext_iff]
  simp only [transform, Fits]

def pack (a b : ℝ) : ℂ := ⟨a+b,a-b⟩

theorem pack_swap (a b c d : ℝ) :
    star (pack a b) = pack c d ↔ a = d ∧ b = c := by
  rw [Complex.ext_iff]
  simp only [pack, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

theorem pack_iff (k : Fin n) (a b : ZMod n → ℝ) :
    (∀ j, b ((k.val : ZMod n) - j) = a j) ↔
    ∀ l, Fits (freq l) (dft (fun j => pack (a j) (b j)) l) k.val := by
  rw [← rev_iff, funext_iff]
  simp only [rev, pack_swap]
  constructor
  · intro h j
    exact ⟨by simpa using (h ((k.val : ZMod n)-j)).symm, h j⟩
  · exact fun h j => (h j).2

assert_kernel_only freq_pow
assert_kernel_only transform
assert_kernel_only rev_iff
assert_kernel_only pack_swap
assert_kernel_only pack_iff

end
end TetraStereo.Combinatorics.RingBoundary.Scan
