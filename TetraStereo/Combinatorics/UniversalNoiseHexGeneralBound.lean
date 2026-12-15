import TetraStereo.KernelOnly
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Opposite-distance gap for arbitrary common bond angles

Let q be the squared two-step span, with 1 < q < 3. The three deficits
are the differences between 1+q and the actual opposite squared spans.
For the nonchair branch the two midpoint and Gram identities force a
positive deficit at least √(12q−3q²)−q. At the first contact with the
closed cube, two deficits are maximal and the third is minus half as
large. Only nonnegativity of the three pair sums is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.General
noncomputable section

def k (q : ℝ) : ℝ := Real.sqrt (12*q-3*q^2) - q

variable {q : ℝ} (lo : 1 < q) (hi : q < 3)
include lo hi

theorem k_sq : k q ^ 2 + 2*q*k q + 4*q^2 = 12*q := by
  have pos : 0 ≤ 12*q-3*q^2 := by
    nlinarith only [mul_pos (show 0 < q by linarith only [lo])
      (show 0 < 4-q by linarith only [hi])]
  unfold k
  linarith only [Real.sq_sqrt pos]

theorem k_pos : 0 < k q := by
  have pos : 0 < q := by linarith only [lo]
  have sum : 0 < k q + 2*q := by
    unfold k
    linarith only [Real.sqrt_nonneg (12*q-3*q^2), pos]
  by_contra! nonpos
  linarith only [k_sq lo hi,mul_nonpos_of_nonpos_of_nonneg nonpos sum.le,
    mul_pos pos (sub_pos.mpr hi)]

theorem k_lt : k q < 2 := by
  by_contra! h
  have pos : 0 < k q + 2 + 2*q := by linarith only [lo,h]
  linarith only [k_sq lo hi,mul_nonneg (sub_nonneg.mpr h) pos.le,sq_pos_of_pos (sub_pos.mpr lo)]

variable {a b c : ℝ}

private theorem extremal (ab : 0 ≤ a+b) (ac : a ≤ c) (bc : b ≤ c) (ck : c ≤ k q)
    (line : a*b+b*c+c*a=0)
    (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0) :
    c = k q ∧ ((a = -k q/2 ∧ b = k q) ∨ (a = k q ∧ b = -k q/2)) := by
  have main : 4*(3-q)*q^2 = 4*q*c + (4*q-c^2)*(a+b) := by
    linear_combination det + c*line
  have qp : 0 < q := by linarith only [lo]
  have bound := k_lt lo hi
  have pos : 0 < c := by
    by_contra! hc
    have zero : c = 0 := by linarith only [ab,ac,bc,hc]
    rw [zero] at main
    linarith only [main,mul_pos (sub_pos.mpr hi) (sq_pos_of_pos qp),
      mul_nonpos_of_nonneg_of_nonpos qp.le (show a+b ≤ 0 by linarith only [ac,bc,hc])]
  have fac : (c-a)*(c-b) = c*(c-2*(a+b)) := by
    linear_combination line
  have p := mul_nonneg (sub_nonneg.mpr ac) (sub_nonneg.mpr bc)
  rw [fac] at p
  have lim := nonneg_of_mul_nonneg_right p pos
  have small : 0 < 4*q-c^2 := by
    have lt := ck.trans_lt bound
    nlinarith only [lo,mul_pos (sub_pos.mpr lt) (show 0 < 2+c by linarith only [pos])]
  have cubic : (c-2*q)*(c^2+2*q*c+4*q^2-12*q) ≤ 0 := by
    linarith only [mul_nonneg small.le lim,main]
  have eq : c = k q := by
    apply le_antisymm ck
    by_contra! lt
    have neg : c^2+2*q*c+4*q^2-12*q < 0 := by
      linarith only [k_sq lo hi,mul_pos (sub_pos.mpr lt)
        (show 0 < k q + c + 2*q by linarith only [lt,pos,lo])]
    linarith only [cubic,mul_pos_of_neg_of_neg
      (show c-2*q < 0 by linarith only [ck,bound,lo]) neg]
  have tight : c-2*(a+b) = 0 := by
    apply (mul_eq_zero.mp (show (4*q-c^2)*(c-2*(a+b)) = 0 by
      rw [eq] at main ⊢
      linear_combination 2*main - (k q-2*q)*(k_sq lo hi))).resolve_left small.ne'
  rw [tight,mul_zero] at fac
  refine ⟨eq,?_⟩
  rcases mul_eq_zero.mp fac with h|h
  · right
    constructor <;> linarith only [eq,tight,h]
  left
  constructor <;> linarith only [eq,tight,h]

theorem equality (ab : 0 ≤ a+b) (bc : 0 ≤ b+c) (ca : 0 ≤ c+a)
    (line : a*b+b*c+c*a=0)
    (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0)
    (ha : a ≤ k q) (hb : b ≤ k q) (hc : c ≤ k q) :
    (a = -k q/2 ∧ b = k q ∧ c = k q) ∨ (a = k q ∧ b = -k q/2 ∧ c = k q) ∨
    (a = k q ∧ b = k q ∧ c = -k q/2) := by
  by_cases m : a ≤ c ∧ b ≤ c
  · obtain ⟨e,h|h⟩ := extremal lo hi ab m.1 m.2 hc line det
    · exact .inl ⟨h.1,h.2,e⟩
    exact .inr (.inl ⟨h.1,h.2,e⟩)
  by_cases n : b ≤ a
  · have ca' : c ≤ a := le_of_not_ge fun t => m ⟨t,n.trans t⟩
    obtain ⟨e,h|h⟩ := extremal lo hi bc n ca' ha (by linarith only [line]) (by linarith only [det])
    · exact .inr (.inl ⟨e,h.1,h.2⟩)
    exact .inr (.inr ⟨e,h.1,h.2⟩)
  have l := le_of_not_ge n
  have cb : c ≤ b := le_of_not_ge fun t => m ⟨l.trans t,t⟩
  obtain ⟨e,h|h⟩ := extremal lo hi ca cb l hb (by linarith only [line]) (by linarith only [det])
  · exact .inr (.inr ⟨h.2,e,h.1⟩)
  exact .inl ⟨h.2,e,h.1⟩

theorem lower (ab : 0 ≤ a+b) (bc : 0 ≤ b+c) (ca : 0 ≤ c+a)
    (line : a*b+b*c+c*a=0)
    (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0) :
    k q ≤ a ∨ k q ≤ b ∨ k q ≤ c := by
  by_contra! h
  rcases equality lo hi ab bc ca line det h.1.le h.2.1.le h.2.2.le with e|e|e
  · exact h.2.1.ne e.2.1
  · exact h.1.ne e.1
  exact h.1.ne e.1

assert_kernel_only k_sq
assert_kernel_only k_pos
assert_kernel_only k_lt
assert_kernel_only equality
assert_kernel_only lower
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.General
