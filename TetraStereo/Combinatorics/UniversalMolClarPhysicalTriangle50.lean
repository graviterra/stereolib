import TetraStereo.Combinatorics.UniversalMolClarPhysicalVacancy50

/-! # Triangular evaluation certificates for the full Z kernel

Each 56-bit field supplies a 50-bit stored spectator mask and a
six-bit elimination order. At each pivot exactly one product
is nonzero. At any other column of equal or later order both
products are zero. This gives an exact rank proof over the complex
numbers, without modular arithmetic or a numerical tolerance.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50 MvPolynomial
open scoped Classical

def sampleAt (p : ℕ) (k : Test) := (p >>> (56*k.val)) % (2^50)
def level (p : ℕ) (k : Test) := (p >>> (56*k.val+50)) % 64

def checkedAt (c p : ℕ) (k : Test) :=
  let b := block (forbidden c (sampleAt p k))
  (side b (witnesses k).left ^^ side b (witnesses k).right) &&
    (List.finRange 39).all fun l =>
      l == k || decide (level p l < level p k) ||
        (!(side b (witnesses l).left) && !(side b (witnesses l).right))

def certify (c p : ℕ) := (List.finRange 39).all (checkedAt c p)

variable {c p : ℕ}

theorem everywhere (h : certify c p = true) : ∀ k, checkedAt c p k = true := by
  simpa only [certify,List.all_eq_true,List.mem_finRange,true_implies] using h

theorem pivot_at {k : Test} (h : checkedAt c p k = true) :
    eval (point c (sampleAt p k)) (trade k).contrast ≠ 0 := by
  simp only [checkedAt,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true] at h
  have d := h.1
  rw [Six.Quad.contrast,map_sub,sub_ne_zero]
  intro e
  have u := (left k c (sampleAt p k)).symm.trans
    ((iff_of_eq (congrArg (· ≠ 0) e)).trans (right k c (sampleAt p k)))
  rw [Bool.eq_iff_iff.mpr u,Bool.xor_self] at d
  contradiction

theorem vanish_at {k l : Test} (h : checkedAt c p k = true) (n : l ≠ k)
    (q : level p k ≤ level p l) :
    eval (point c (sampleAt p k)) (trade l).contrast = 0 := by
  simp only [checkedAt,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨x,y⟩ := (h.2 l).resolve_left (not_or.mpr ⟨n,q.not_gt⟩)
  rw [Six.Quad.contrast,map_sub]
  exact sub_eq_zero.mpr (Eq.trans
    (not_ne_iff.mp (mt (left l c (sampleAt p k)).mp (by simp only [x,Bool.false_eq_true,not_false_eq_true])))
    (not_ne_iff.mp (mt (right l c (sampleAt p k)).mp (by simp only [y,Bool.false_eq_true,not_false_eq_true]))).symm)

theorem solve_below {t : ℕ} (h : ∀ k, level p k < t → checkedAt c p k = true)
    {a : Test → ℂ} (m : ∀ k, level p k < t → eval (point c (sampleAt p k)) (kernelForm a) = 0) :
    ∀ k, level p k < t → a k = 0 := by
  intro k u
  generalize f : level p k = n at u
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have s := h k (f.trans_lt u)
    have e := m k (f.trans_lt u)
    rw [kernelForm,map_sum,sum_eq_single_of_mem k (mem_univ _)] at e
    · rw [map_mul,eval_C] at e
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_right (pivot_at s))).resolve_right
        (gain_ne k)
    intro l _ ne
    rw [map_mul,eval_C]
    by_cases d : level p l < n
    · rw [ih _ d l rfl (d.trans u),zero_div,zero_mul]
    rw [vanish_at s ne (by omega),mul_zero]

theorem pivot (h : certify c p = true) (k : Test) :
    eval (point c (sampleAt p k)) (trade k).contrast ≠ 0 := pivot_at (everywhere h k)

theorem vanish (h : certify c p = true) {k l : Test} (n : l ≠ k)
    (q : level p k ≤ level p l) :
    eval (point c (sampleAt p k)) (trade l).contrast = 0 := vanish_at (everywhere h k) n q

theorem solve (h : certify c p = true) {a : Test → ℂ}
    (m : ∀ k, eval (point c (sampleAt p k)) (kernelForm a) = 0) :
    ∀ k, a k = 0 :=
  fun k => solve_below (t := 64) (fun l _ => everywhere h l) (fun l _ => m l) k
    (Nat.mod_lt _ (by decide))

assert_kernel_only solve_below
assert_kernel_only pivot
assert_kernel_only vanish
assert_kernel_only solve
end TetraStereo.Clar.Physical.Tile
