import TetraStereo.Combinatorics.UniversalChoiceBoxCheck

/-!
# Absolute-precision approximation of a real algebraic coordinate

One symbolic query tree suffices for every refinement of a code. The
guard evaluations use only rationals and compare the requested index
with the rank of each midpoint. The input need not have a known
separation bound between roots.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell

def depth (q : List ℚ) (k : ℕ) := exponent q + 1 + k

def enclose (c : RootCode) (k : ℕ) : Bracket :=
  shrink (rankQuery c.1) c.2 (bracket c.1) (depth c.1 k)

theorem enclose_width (c : RootCode) (k : ℕ) :
    (enclose c k).2 - (enclose c k).1 = (1:ℚ) / 2^k := by
  change width _ = _
  rw [enclose,width_shrink]
  simp only [width,bracket,depth,pow_add,pow_one]
  field_simp
  ring

theorem enclose_spec {c : RootCode} {x : ℝ} (h : Represents c x) (k : ℕ) :
    ((enclose c k).1 : ℝ) ≤ x ∧ x < ((enclose c k).2 : ℝ) ∧
    (enclose c k).2 - (enclose c k).1 = (1:ℚ)/2^k := by
  have b := shrink_spec h (bracket_spec h) (depth c.1 k)
  exact ⟨b.1,b.2,enclose_width _ _⟩

/-- Refinement remains nested even for a malformed code. The interval
then has no interpretation as an enclosure of the requested root. -/
theorem enclose_nested (c : RootCode) {k l : ℕ} (hl : k ≤ l) :
    (enclose c k).1 ≤ (enclose c l).1 ∧ (enclose c l).2 ≤ (enclose c k).2 := by
  induction l,hl using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ l _ ih =>
    have w := enclose_width c l
    have order : (enclose c l).1 ≤ (enclose c l).2 :=
      sub_nonneg.mp (w.symm ▸ (by positivity : (0:ℚ) ≤ 1/2^l))
    rw [show enclose c (l+1) = half (rankQuery c.1) c.2 (enclose c l) by rfl]
    simp only [half,midQ]
    split <;> simp only <;> constructor <;> linarith [ih.1,ih.2]

/-- Exact absolute error for decimal/export clients. -/
theorem enclose_error {c : RootCode} {x : ℝ} (h : Represents c x) (k : ℕ) :
    |x - ((enclose c k).1 : ℝ)| < (1:ℝ) / 2^k := by
  obtain ⟨lo,hi,w⟩ := enclose_spec h k
  have e : ((enclose c k).2:ℝ) - (enclose c k).1 = (1:ℝ)/2^k := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using
      congrArg (fun q : ℚ => (q:ℝ)) w
  rw [abs_of_nonneg (sub_nonneg.mpr lo),← e]
  exact sub_lt_sub_right hi _

assert_kernel_only enclose_width
assert_kernel_only enclose_spec
assert_kernel_only enclose_nested
assert_kernel_only enclose_error

end TetraStereo.Combinatorics.Universal.Choice
