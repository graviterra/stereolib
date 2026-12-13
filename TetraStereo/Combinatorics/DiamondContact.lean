import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Separation of hydrogen sites on the diamond lattice

In four integer coordinates the two carbon sublattices have sums zero and
one. Forgetting the common diagonal by the tetrahedral Gram matrix gives
three times squared length. All physical lengths here are in picometres.
The proof only uses distances among two parents and their two vacant sites.
-/

namespace TetraStereo.Combinatorics.DiamondContact

abbrev Point := Fin 4 → ℤ

def axis (i : Fin 4) : Point := fun j => if j = i then 1 else 0

def level (x : Point) : ℤ := ∑ i, x i

def site (x : Point) : Prop := level x = 0 ∨ level x = 1

def edge (x y : Point) : Prop := ∃ i, x - y = axis i ∨ y - x = axis i

private def squares (x : Point) : ℤ := ∑ i, (x i)^2

/-- The lattice Gram form has diagonal 3 and off-diagonal entries −1. -/
def gram (x : Point) : ℤ := 4 * squares x - level x ^ 2

/-- Carbon spacing 154, with the H atom 109 along the vacant direction. -/
def hydrogen (p r : Point) : Point := fun i => 45 * p i + 109 * r i

private theorem level_sub (x y : Point) : level (x - y) = level x - level y := by
  simp [level, Finset.sum_sub_distrib]

private theorem level_axis (i : Fin 4) : level (axis i) = 1 := by
  simp [level, axis]

private theorem gram_axis (i : Fin 4) : gram (axis i) = 3 := by
  rw [gram, level_axis]
  simp [squares, axis, ite_pow]

private theorem gram_symm (x y : Point) : gram (x - y) = gram (y - x) := by
  simp only [gram, squares, level_sub, Pi.sub_apply, Fin.sum_univ_four]
  ring

private theorem edge_gram {x y : Point} (h : edge x y) : gram (x - y) = 3 := by
  obtain ⟨i, hi | hi⟩ := h
  · rw [hi, gram_axis]
  · rw [gram_symm, hi, gram_axis]

private theorem edge_level {x y : Point} (hx : site x) (hy : site y) (h : edge x y) :
    level x + level y = 1 := by
  obtain ⟨i, hi⟩ := h
  have hh : level (x-y) = 1 ∨ level (y-x) = 1 := by
    rcases hi with e | e
    · left; rw [e, level_axis]
    · right; rw [e, level_axis]
  rw [level_sub, level_sub] at hh
  unfold site at hx hy
  omega

private theorem small_zero {x : Point} (h : level x = 0) (hs : squares x < 2) :
    x = 0 := by
  have unit (a : ℤ) : a = 0 ∨ 1 ≤ a ^ 2 := by
    by_cases e : a = 0
    · exact Or.inl e
    right
    have ha : a ≤ -1 ∨ 1 ≤ a := by omega
    rcases ha with ha | ha <;> nlinarith
  simp only [level, squares, Fin.sum_univ_four] at h hs
  have a := unit (x 0)
  have b := unit (x 1)
  have c := unit (x 2)
  have d := unit (x 3)
  have a' := sq_nonneg (x 0)
  have b' := sq_nonneg (x 1)
  have c' := sq_nonneg (x 2)
  have d' := sq_nonneg (x 3)
  funext i
  simp only [Pi.zero_apply]
  fin_cases i <;> simp <;> omega

private theorem squares_step (x : Point) (i : Fin 4) :
    squares (x - axis i) = squares x - 2 * x i + 1 := by
  fin_cases i <;> simp [squares, axis, Fin.sum_univ_four] <;> ring

private theorem small_one {x : Point} (h : level x = 1) (hs : squares x < 3) :
    ∃ i, x = axis i := by
  have pos : ∃ i, 1 ≤ x i := by
    by_contra! hneg
    simp only [level, Fin.sum_univ_four] at h
    have a := hneg 0
    have b := hneg 1
    have c := hneg 2
    have d := hneg 3
    omega
  obtain ⟨i, hi⟩ := pos
  refine ⟨i, sub_eq_zero.mp (small_zero ?_ ?_)⟩
  · rw [level_sub, h, level_axis, sub_self]
  · rw [squares_step]
    omega

private theorem same {x y : Point} (h : level x = level y) (hne : x ≠ y) :
    8 ≤ gram (x - y) := by
  have l : level (x - y) = 0 := by rw [level_sub, h, sub_self]
  have s : 2 ≤ squares (x - y) := by
    by_contra! e
    exact hne (sub_eq_zero.mp (small_zero l e))
  rw [gram, l]
  omega

private theorem opposite {x y : Point} (hx : site x) (hy : site y)
    (h : level x ≠ level y) : 3 ≤ gram (x - y) ∧ (¬ edge x y → 11 ≤ gram (x - y)) := by
  have pos {a b : Point} (l : level (a - b) = 1) :
      3 ≤ gram (a - b) ∧ (¬ edge a b → 11 ≤ gram (a - b)) := by
    by_cases hs : squares (a - b) < 3
    · obtain ⟨i, hi⟩ := small_one l hs
      have he : edge a b := ⟨i, Or.inl hi⟩
      exact ⟨le_of_eq (edge_gram he).symm, fun hn => (hn he).elim⟩
    · rw [gram, l]
      omega
  unfold site at hx hy
  by_cases e : level (x - y) = 1
  · exact pos e
  rw [gram_symm]
  have hh := pos (a := y) (b := x) (by rw [level_sub] at e ⊢; omega)
  exact ⟨hh.1, fun hn => hh.2 fun ⟨i, hi⟩ => hn ⟨i, hi.symm⟩⟩

private theorem level_hydrogen (p r : Point) :
    level (hydrogen p r) = 45 * level p + 109 * level r := by
  simp [level, hydrogen, Finset.sum_add_distrib, Finset.mul_sum]

private theorem scalar (a b c d : ℤ) :
    (45*a + 109*b - (45*c + 109*d))^2 =
      2025*(a-c)^2 + 11881*(b-d)^2 +
        4905*((b-c)^2 + (a-d)^2 - (a-b)^2 - (c-d)^2) := by
  ring

/-- Interpolation along two edges reduces the hydrogen contact to four
lattice distances. The subtracted 6 accounts for the two unit edges. -/
theorem interpolation {p q r s : Point} (pr : edge p r) (qs : edge q s) :
    gram (hydrogen p r - hydrogen q s) =
      2025 * gram (p - q) + 11881 * gram (r - s) +
        4905 * (gram (r - q) + gram (p - s) - 6) := by
  have h : (6 : ℤ) = gram (p - r) + gram (q - s) := by
    rw [edge_gram pr, edge_gram qs]
    decide
  rw [h, ← sub_sub]
  simp only [gram, squares, level_sub, level_hydrogen, Pi.sub_apply, hydrogen,
    Fin.sum_univ_four, scalar]
  ring

/-- The two parent sites are occupied, the other two vacant. Exclude
both a vacancy shared by the parents and a pair of adjacent vacancies.
The latter exclusion also rules out the trans three-edge path. -/
theorem separated {p q r s : Point} (hp : site p) (hq : site q) (hr : site r) (hs : site s)
    (pr : edge p r) (qs : edge q s) (pq : p ≠ q) (rs : r ≠ s) (rq : r ≠ q) (ps : p ≠ s)
    (nrq : ¬ edge r q) (nps : ¬ edge p s) (nrs : ¬ edge r s) :
    185816 ≤ gram (hydrogen p r - hydrogen q s) := by
  rw [interpolation pr qs]
  have l := edge_level hp hr pr
  have m := edge_level hq hs qs
  unfold site at hp hq hr hs
  by_cases h : level p = level q
  · have a := same h pq
    have b := same (by omega) rs
    have c := (opposite hr hq (by omega)).2 nrq
    have d := (opposite hp hs (by omega)).2 nps
    omega
  · have a := (opposite hp hq h).1
    have b := (opposite hr hs (by omega)).2 nrs
    have c := same (by omega) rq
    have d := same (by omega) ps
    omega

private theorem squares_axis (i : Fin 4) : squares (axis i) = 1 := by
  simp [squares, axis, ite_pow]

private theorem gram_pair {i j : Fin 4} (h : i ≠ j) :
    gram (axis i - axis j) = 8 := by
  rw [gram, level_sub, level_axis, level_axis, squares_step, squares_axis]
  simp [axis, h.symm]

/-- A shared vacancy gives separation strictly below 200 pm. -/
theorem one_gap {p q r : Point} (hp : site p) (hq : site q) (hr : site r)
    (pr : edge p r) (qr : edge q r) (pq : p ≠ q) :
    gram (hydrogen p r - hydrogen q r) = 16200 := by
  have l := edge_level hp hr pr
  have m := edge_level hq hr qr
  have a : gram (p - q) = 8 := by
    obtain ⟨i, hi⟩ := pr
    obtain ⟨j, hj⟩ := qr
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have e : p - q = axis i - axis j := by rw [← hi, ← hj, sub_sub_sub_cancel_right]
      rw [e, gram_pair]
      intro bad
      rw [bad, sub_self] at e
      exact pq (sub_eq_zero.mp e)
    · have x := congrArg level hi
      have y := congrArg level hj
      rw [level_sub, level_axis] at x y
      omega
    · have x := congrArg level hi
      have y := congrArg level hj
      rw [level_sub, level_axis] at x y
      omega
    · have e : q - p = axis i - axis j := by rw [← hi, ← hj, sub_sub_sub_cancel_left]
      rw [gram_symm, e, gram_pair]
      intro bad
      rw [bad, sub_self] at e
      exact pq (sub_eq_zero.mp e).symm
  have b : gram (r - r) = 0 := by simp [gram, level, squares]
  rw [interpolation pr qr, a, b, gram_symm r q, edge_gram qr, edge_gram pr]
  decide

/-- Orient the path from the level-zero end. A nonbacktracking
three-edge gap has two different lengths according to whether the outer
directions agree. Only the distinct-direction case violates 200 pm. -/
theorem two_gap {p q r s : Point} {i j k : Fin 4} (hi : r - p = axis i)
    (hj : r - s = axis j) (hk : q - s = axis k) (hij : i ≠ j) (hkj : k ≠ j) :
    gram (hydrogen p r - hydrogen q s) = if i = k then 123168 else 106968 := by
  have a : p - s = axis j - axis i := by rw [← hj, ← hi, sub_sub_sub_cancel_left]
  have b : r - q = axis j - axis k := by rw [← hj, ← hk, sub_sub_sub_cancel_right]
  have c : p - q = axis j - axis i - axis k := by rw [← a, ← hk, sub_sub_sub_cancel_right]
  have d : gram (p - q) = if i = k then 19 else 11 := by
    rw [c, gram, level_sub, level_sub, level_axis, level_axis, level_axis,
      squares_step, squares_step, squares_axis, Pi.sub_apply]
    by_cases e : i = k
    · subst k
      simp [axis, hij]
    · simp [axis, e, Ne.symm e, hij, hkj]
  rw [interpolation ⟨i, Or.inr hi⟩ ⟨k, Or.inl hk⟩, d, hj, gram_axis, a, b,
    gram_pair hij.symm, gram_pair hkj.symm]
  split <;> decide

/-- The Cartesian form for direction vectors (1,1,1), (1,−1,−1),
(−1,1,−1) and (−1,−1,1), before division by √3. -/
theorem cartesian (x : Point) :
    gram x = (x 0 + x 1 - x 2 - x 3)^2 + (x 0 - x 1 + x 2 - x 3)^2 +
      (x 0 - x 1 - x 2 + x 3)^2 := by
  simp only [gram, squares, level, Fin.sum_univ_four]
  ring

private theorem orient {x y : Point} (hx : level x = 1) (hy : level y = 0)
    (h : edge x y) : ∃ i, x - y = axis i := by
  obtain ⟨i, e | e⟩ := h
  · exact ⟨i, e⟩
  · have bad := congrArg level e
    rw [level_sub, level_axis] at bad
    omega

private theorem adjacent_oriented {p q r s : Point} (hp : level p = 0) (hq : level q = 1)
    (hr : level r = 1) (hs : level s = 0) (pr : edge p r) (qs : edge q s) (rs : edge r s)
    (rq : r ≠ q) (ps : p ≠ s) :
    gram (hydrogen p r - hydrogen q s) = 123168 ∨
      gram (hydrogen p r - hydrogen q s) = 106968 := by
  obtain ⟨i, hi⟩ := orient hr hp (by obtain ⟨i, hi⟩ := pr; exact ⟨i, hi.symm⟩)
  obtain ⟨j, hj⟩ := orient hr hs rs
  obtain ⟨k, hk⟩ := orient hq hs qs
  have a : i ≠ j := by
    rintro rfl
    exact ps (sub_right_injective (hi.trans hj.symm))
  have b : k ≠ j := by
    rintro rfl
    exact rq (sub_left_injective (hj.trans hk.symm))
  rw [two_gap hi hj hk a b]
  split <;> simp

/-- Assuming no shared vacancy, adjacent vacancies are necessary and
sufficient for a contact below the sharp bound. Adjacent vacancies allow
exactly two values, both below that bound but on opposite sides of 200 pm. -/
theorem contact {p q r s : Point} (hp : site p) (hq : site q) (hr : site r) (hs : site s)
    (pr : edge p r) (qs : edge q s) (pq : p ≠ q) (rq : r ≠ q) (ps : p ≠ s)
    (nrq : ¬ edge r q) (nps : ¬ edge p s) :
    (gram (hydrogen p r - hydrogen q s) < 185816 ↔ edge r s) ∧
    (edge r s → gram (hydrogen p r - hydrogen q s) = 123168 ∨
      gram (hydrogen p r - hydrogen q s) = 106968) := by
  have gap (rs : edge r s) : gram (hydrogen p r - hydrogen q s) = 123168 ∨
      gram (hydrogen p r - hydrogen q s) = 106968 := by
    have a := edge_level hp hr pr
    have b := edge_level hq hs qs
    have c := edge_level hr hs rs
    rcases hp with h | h
    · exact adjacent_oriented h (by omega) (by omega) (by omega) pr qs rs rq ps
    · rw [gram_symm]
      obtain ⟨j, hj⟩ := rs
      exact adjacent_oriented (by omega) h (by omega) (by omega) qs pr
        ⟨j, hj.symm⟩ ps.symm rq.symm
  refine ⟨⟨?_, fun h => ?_⟩, gap⟩
  · intro h
    by_contra n
    have ne : r ≠ s := by rintro rfl; exact nps pr
    exact (not_lt.mpr (separated hp hq hr hs pr qs pq ne rq ps nrq nps n)) h
  · have e := gap h
    omega

/-- Two adjacent parents and two vacant directions give equality. -/
theorem sharp : ∃ p q r s : Point,
    site p ∧ site q ∧ site r ∧ site s ∧ edge p r ∧ edge q s ∧
    p ≠ q ∧ r ≠ s ∧ r ≠ q ∧ p ≠ s ∧ ¬ edge r q ∧ ¬ edge p s ∧ ¬ edge r s ∧
    gram (hydrogen p r - hydrogen q s) = 185816 := by
  refine ⟨0, axis 2, axis 0, axis 2 - axis 1, ?_⟩
  unfold site edge
  decide

assert_kernel_only TetraStereo.Combinatorics.DiamondContact.interpolation
assert_kernel_only TetraStereo.Combinatorics.DiamondContact.separated
assert_kernel_only TetraStereo.Combinatorics.DiamondContact.one_gap
assert_kernel_only TetraStereo.Combinatorics.DiamondContact.two_gap
assert_kernel_only TetraStereo.Combinatorics.DiamondContact.cartesian
assert_kernel_only TetraStereo.Combinatorics.DiamondContact.contact
assert_kernel_only TetraStereo.Combinatorics.DiamondContact.sharp

end TetraStereo.Combinatorics.DiamondContact
