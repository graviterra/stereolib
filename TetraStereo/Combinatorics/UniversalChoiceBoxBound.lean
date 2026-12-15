import TetraStereo.Combinatorics.UniversalCellAlgebraicRankQuery
import Mathlib.Data.Rat.Floor

/-!
# A terminating dyadic bracket from an arbitrary coefficient list

The bracket theorem needs no normalization, even for trailing zeros.
For the elementary bound M below, every nonzero tail polynomial has
absolute value at least 1/M when the argument lies outside ±M².
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
open Polynomial

def mass : List ℚ → ℚ
  | [] => 1
  | a::q => |a| + |a⁻¹| + mass q

theorem mass_one (q : List ℚ) : 1 ≤ mass q := by
  induction q with
  | nil => exact le_rfl
  | cons a q ih =>
    rw [mass]
    exact le_add_of_nonneg_of_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) ih

private theorem grow (q : List ℚ) (x M : ℝ) (m : (mass q:ℝ) ≤ M)
    (far : M^2 ≤ |x|) (nz : readCoeffs q ≠ 0) :
    1 ≤ M * |aeval x (readCoeffs q)| := by
  induction q with
  | nil => exact (nz rfl).elim
  | cons a q ih =>
    have one : 1 ≤ (mass q:ℝ) := by exact_mod_cast mass_one q
    rw [mass] at m
    push_cast at m
    have big : 1 ≤ M := by linarith [abs_nonneg (a:ℝ),abs_nonneg ((a:ℝ)⁻¹)]
    have pos : 0 ≤ M := zero_le_one.trans big
    by_cases n : readCoeffs q = 0
    · have ne : (a:ℝ) ≠ 0 := by
        have h : a ≠ 0 := by intro h; simp [readCoeffs,n,h] at nz
        exact_mod_cast h
      have inv : |(a:ℝ)⁻¹| ≤ M := by linarith [abs_nonneg (a:ℝ)]
      simp only [readCoeffs,n,mul_zero,add_zero,aeval_C,show algebraMap ℚ ℝ a = (a:ℝ) from rfl]
      exact (show 1 = |(a:ℝ)⁻¹| * |(a:ℝ)| by rw [← abs_mul,inv_mul_cancel₀ ne,abs_one]).le.trans
        (mul_le_mul_of_nonneg_right inv (abs_nonneg _))
    have tail := ih (by linarith [abs_nonneg (a:ℝ),abs_nonneg ((a:ℝ)⁻¹)]) n
    have large : M ≤ |x * aeval x (readCoeffs q)| := by
      rw [abs_mul]
      calc
        M ≤ M * (M * |aeval x (readCoeffs q)|) := le_mul_of_one_le_right pos tail
        _ = M^2 * |aeval x (readCoeffs q)| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right far (abs_nonneg _)
    simp only [readCoeffs,map_add,map_mul,aeval_C,aeval_X,show algebraMap ℚ ℝ a = (a:ℝ) from rfl]
    apply one_le_mul_of_one_le_of_one_le big
    have triangle := abs_sub_le ((a:ℝ) + x * aeval x (readCoeffs q)) 0 (a:ℝ)
    rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at triangle
    linarith [abs_nonneg ((a:ℝ)⁻¹)]

theorem root_bound {c : RootCode} {x : ℝ} (h : Represents c x) :
    |x| < (mass c.1 : ℝ)^2 := by
  obtain ⟨nz,zero⟩ := (mem_realRoots _ _).mp h.1
  by_contra! far
  have big := grow _ _ _ le_rfl far nz
  norm_num [zero] at big

/-- Rounding up the rational bound and taking one more binary digit
ensures strict inequalities at both ends of the starting interval. -/
def exponent (q : List ℚ) := Nat.log2 ⌈mass q ^ 2⌉₊ + 1

theorem start_bound {c : RootCode} {x : ℝ} (h : Represents c x) :
    |x| < (2:ℝ) ^ exponent c.1 := by
  have upper : mass c.1 ^ 2 < (2:ℚ) ^ exponent c.1 := by
    apply (Nat.le_ceil (mass c.1 ^ 2)).trans_lt
    unfold exponent
    exact_mod_cast (Nat.lt_log2_self (n := ⌈mass c.1 ^ (2:ℕ)⌉₊))
  exact (root_bound h).trans (by exact_mod_cast upper)

assert_kernel_only root_bound
assert_kernel_only start_bound

end TetraStereo.Combinatorics.Universal.Choice
