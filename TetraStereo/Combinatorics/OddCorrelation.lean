import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import TetraStereo.KernelOnly

/-! # Recovering even phase relations from short odd products

A short witness for an occupied frequency `a` is a supported zero-sum
word `a :: tail` of odd length at most five. Comparing this word with
a word two entries longer gives both opposite-pair products and
three-for-one replacements. Frequencies may repeat.

The witness and observation hypotheses are explicit. Their derivation
for Fourier transforms and any conclusion about shifts of the original
record are separate arguments.
-/

namespace TetraStereo.Combinatorics.OddCorrelation

variable {G K : Type*} [AddCommGroup G] [Field K]

/-- Agreement on all zero-sum words of odd length through degree seven. -/
def Agree (X Y : G → K) : Prop :=
  ∀ w : List G, w.sum = 0 → w.length % 2 = 1 → w.length ≤ 7 →
    (w.map X).prod = (w.map Y).prod

/-- A nonzero product requires every entry of the tail to be occupied. -/
def Covered (X : G → K) : Prop :=
  ∀ a, X a ≠ 0 → ∃ t : List G, a + t.sum = 0 ∧ t.length % 2 = 0 ∧
    t.length ≤ 4 ∧ (t.map X).prod ≠ 0

/-- The occupied frequencies are closed under negation, as for a real signal. -/
def SymmetricSupport (X : G → K) : Prop := ∀ a, X a ≠ 0 → X (-a) ≠ 0

/-- The ratio is used only at occupied frequencies. -/
def ratio (X Y : G → K) (a : G) := Y a / X a

variable {X Y : G → K} {a b c d : G}

private theorem compare_words (agree : Agree X Y) (cover : Covered X)
    (ha : X a ≠ 0) :
    ∃ u v : K, u ≠ 0 ∧ X a * u = Y a * v ∧
      ∀ b c d : G, b + c + d = a →
        X b * X c * X d * u = Y b * Y c * Y d * v := by
  obtain ⟨t, zero, even, short, nz⟩ := cover a ha
  refine ⟨(t.map X).prod, (t.map Y).prod, nz, ?_, ?_⟩
  · simpa only [List.map_cons, List.prod_cons] using
      agree (a :: t) (by simpa using zero) (by rw [List.length_cons]; omega)
        (by rw [List.length_cons]; omega)
  · intro b c d sum
    have total : (b :: c :: d :: t).sum = 0 := by
      simp only [List.sum_cons, ← add_assoc, sum, zero]
    simpa only [List.map_cons, List.prod_cons, mul_assoc] using
      agree (b :: c :: d :: t) total (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)

/-- Every occupied frequency of the first record survives in the second. -/
theorem occupied (agree : Agree X Y) (cover : Covered X) (ha : X a ≠ 0) : Y a ≠ 0 := by
  obtain ⟨u, v, hu, eq, _⟩ := compare_words agree cover ha
  intro miss
  exact mul_ne_zero ha hu (by rw [eq, miss, zero_mul])

/-- Pad one witness by any opposite pair. The added frequencies may lie
outside the support. The occupied anchor excludes the empty record. -/
theorem pair_product (agree : Agree X Y) (cover : Covered X) (ha : X a ≠ 0) (b : G) :
    X b * X (-b) = Y b * Y (-b) := by
  obtain ⟨u, v, hu, eq, replace⟩ := compare_words agree cover ha
  apply mul_right_cancel₀ (mul_ne_zero ha hu)
  have padded := replace b (-b) a (by simp)
  rw [mul_assoc (X b * X (-b)), mul_assoc (Y b * Y (-b)), ← eq] at padded
  exact padded

/-- For a second record with symmetric support, the pair products
also exclude additional occupied frequencies. -/
theorem same_support (agree : Agree X Y) (cover : Covered X) (ha : X a ≠ 0)
    (symm : SymmetricSupport Y) (b : G) : X b ≠ 0 ↔ Y b ≠ 0 := by
  refine ⟨occupied agree cover, fun hb miss => ?_⟩
  exact mul_ne_zero hb (symm b hb) (by rw [← pair_product agree cover ha, miss, zero_mul])

theorem ratio_opposite (agree : Agree X Y) (cover : Covered X)
    (ha : X a ≠ 0) (hna : X (-a) ≠ 0) :
    ratio X Y a * ratio X Y (-a) = 1 := by
  rw [ratio, ratio, div_mul_div_comm, ← pair_product agree cover ha,
    div_self (mul_ne_zero ha hna)]

/-- Replace one occupied frequency by three having the same sum.
The common tail cancels without knowing the ratio of its products. -/
theorem ratio_triple (agree : Agree X Y) (cover : Covered X)
    (ha : X a ≠ 0) (hb : X b ≠ 0) (hc : X c ≠ 0) (hd : X d ≠ 0)
    (sum : b + c + d = a) :
    ratio X Y a = ratio X Y b * ratio X Y c * ratio X Y d := by
  obtain ⟨u, v, hu, eq, replace⟩ := compare_words agree cover ha
  unfold ratio
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff ha (mul_ne_zero (mul_ne_zero hb hc) hd)]
  apply mul_right_cancel₀ hu
  rw [mul_assoc (Y a), replace b c d sum, mul_left_comm (Y a), ← eq,
    mul_assoc (Y b * Y c * Y d)]

/-- Ratios multiply to one on every supported zero-sum quadruple. -/
theorem ratio_four_zero (agree : Agree X Y) (cover : Covered X) (symm : SymmetricSupport X)
    (ha : X a ≠ 0) (hb : X b ≠ 0) (hc : X c ≠ 0) (hd : X d ≠ 0)
    (sum : a + b + c + d = 0) :
    ratio X Y a * ratio X Y b * ratio X Y c * ratio X Y d = 1 := by
  have triple : a + b + c = -d := by
    rw [← add_zero (a + b + c), ← add_neg_cancel d, ← add_assoc, sum, zero_add]
  rw [← ratio_triple agree cover (symm d hd) ha hb hc triple, mul_comm,
    ratio_opposite agree cover hd (symm d hd)]

/-- Equal two-term sums on the support have equal ratio products. -/
theorem ratio_four (agree : Agree X Y) (cover : Covered X) (symm : SymmetricSupport X)
    (ha : X a ≠ 0) (hb : X b ≠ 0) (hc : X c ≠ 0) (hd : X d ≠ 0)
    (sum : a + b = c + d) :
    ratio X Y a * ratio X Y b = ratio X Y c * ratio X Y d := by
  have triple : a + b + -d = c := by rw [sum, add_assoc, add_neg_cancel, add_zero]
  rw [ratio_triple agree cover hc ha hb (symm d hd) triple, mul_assoc,
    mul_comm (ratio X Y (-d)), ratio_opposite agree cover hd (symm d hd), mul_one]

/-- Several channels may project to the same frequency. Only entries
marked by `grade` count toward parity. A single nonzero odd product of
length at most three lets us compare all zero-sum products through
length four, including those with even grade. -/
theorem mixed_four {I : Type*} (freq : I → G) (grade : I → Bool) (A B : I → K)
    (agree : ∀ w : List I, (w.map freq).sum = 0 → w.countP grade % 2 = 1 →
      w.length ≤ 7 → (w.map A).prod = (w.map B).prod)
    (witness : ∃ t : List I, (t.map freq).sum = 0 ∧ t.countP grade % 2 = 1 ∧
      t.length ≤ 3 ∧ (t.map A).prod ≠ 0)
    (w : List I) (zero : (w.map freq).sum = 0) (short : w.length ≤ 4) :
    (w.map A).prod = (w.map B).prod := by
  by_cases odd : w.countP grade % 2 = 1
  · exact agree w zero odd (by omega)
  obtain ⟨t, total, parity, size, nz⟩ := witness
  have common := agree t total parity (by omega)
  have padded := agree (w ++ t) (by rw [List.map_append, List.sum_append, zero, total, zero_add])
    (by rw [List.countP_append]; omega) (by rw [List.length_append]; omega)
  simp only [List.map_append, List.prod_append, ← common] at padded
  exact mul_right_cancel₀ nz padded

assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.occupied
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.pair_product
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.same_support
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.ratio_opposite
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.ratio_triple
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.ratio_four_zero
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.ratio_four
assert_kernel_only TetraStereo.Combinatorics.OddCorrelation.mixed_four

end TetraStereo.Combinatorics.OddCorrelation
