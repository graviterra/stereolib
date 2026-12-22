import TetraStereo.Combinatorics.FourLawSZShiftSym
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Scalar stabilizers and pair moments on a cyclic quotient. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

/-- A nonzero pair moment has even weight by exchanging its two arguments.
It also has weight divisible by the order of every scalar symmetry. -/
theorem scalar_dvd {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)} {u : ZMod p}
    (two : (2:ZMod p) ≠ 0) (nu : u ≠ 0) (ho : Odd (orderOf u))
    (sx : dilate u X = X) {i : ℕ} (nz : B X i ≠ 0) :
    2 * orderOf u ∣ i := by
  have scaleB := (scale nu sx i).1
  have ui : u^i = 1 := mul_right_cancel₀ nz (scaleB.symm.trans (one_mul _).symm)
  apply ho.coprime_two_left.mul_dvd_of_dvd_of_dvd _ (orderOf_dvd_of_pow_eq_one ui)
  rcases Nat.even_or_odd i with ev | od
  · exact ev.two_dvd
  have anti : B X i = -B X i := by
    unfold B
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show y-x = -(x-y) by ring,od.neg_pow]
  exact False.elim (mul_ne_zero two nz (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp anti))

/-- The square of the quotient step belongs to the original scalar group.
This only uses the group order and works without an odd-order hypothesis. -/
theorem scalar_exponent {p : ℕ} [Fact p.Prime] (u : ZMod p) (nu : u ≠ 0)
    (g : (ZMod p)ˣ) (gen : orderOf g = p-1) {b : ℕ}
    (sz : p-1 = 2 * orderOf u * b) : ∃ j : ℕ, (g.val^b)^2 = u^j := by
  let v : (ZMod p)ˣ := Units.mk0 u nu
  have pos : 0 < orderOf u := by
    change 0 < orderOf (v : ZMod p)
    rw [orderOf_units]
    exact orderOf_pos v
  haveI : NeZero (orderOf u) := ⟨pos.ne'⟩
  have prim : IsPrimitiveRoot u (orderOf u) := IsPrimitiveRoot.iff_orderOf.mpr rfl
  have root : ((g.val^b)^2)^orderOf u = 1 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm b,← sz]
    rw [← gen,← orderOf_units (y := g),pow_orderOf_eq_one]
  obtain ⟨j,_,eq⟩ := prim.eq_pow_of_pow_eq_one root
  exact ⟨j,eq.symm⟩

assert_kernel_only scalar_dvd
assert_kernel_only scalar_exponent
#print axioms scalar_dvd
#print axioms scalar_exponent
end
end TetraStereo.Four.Midpoint
