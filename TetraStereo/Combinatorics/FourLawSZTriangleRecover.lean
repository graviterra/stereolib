import TetraStereo.Combinatorics.FourLawSZTriangleTest

/-! Replace frequency six in the two-neighbor recovery theorem by the
one-sided nonsquare test on the reference set. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {u v : ℕ}
variable {R : Type*} [CommRing R] [IsDomain R]

theorem Gap.six_cubic (g : Gap X Y u v) (six : u+v+2 = 6) :
    (C X 2)^2 ≠ (C Y 2)^2 := by
  have := g.low
  have := g.order
  obtain rfl : u = 2 := by omega
  obtain rfl : v = 2 := by omega
  intro eq
  apply mul_ne_zero g.plusC.2 g.minusC.2
  rw [Pi.add_apply,Pi.sub_apply]
  linear_combination eq

theorem CubicTest.midpoints (t : CubicTest X) (a : Aligned X Y)
    (tie : SixData X Y (ZMod p)) (eight : Visible X Y 8) (ten : Visible X Y 10) :
    (C X 2)^2 = (C Y 2)^2 := by
  rw [expandC2 a.cx,expandC2 a.cy,← a.size,mul_pow _ (S X 3),mul_pow _ (S Y 3),t.eq a tie eight ten]

/-- No active pair at degree six is needed. The higher coverage condition
starts at twelve, and all tests after alignment are on the reference. -/
theorem by_cubic (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (two : B X 2 ≠ 0) (four : B X 4 ≠ 0) (test : CubicTest X)
    (eight : Active X ρ 8) (ten : Active X ρ 10)
    (cover : ∀ n, Even n → 12 ≤ n → n ≤ 2*X.card → ¬Active X ρ n →
      Active X ρ (n+2) ∧ Active X ρ (n+4)) : X = Y ∨ X = refl Y := by
  have a := pairs.aligned center
  have vis (n : ℕ) := transfer (n := n) ρ tie.data pairs.detectors
  have sq := test.midpoints a tie.data (vis _ eight) (vis _ ten)
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have lift (n : ℕ) (h : Active X ρ n) : Visible X Z n := by
    rcases hz with q|q
    · rw [q]; exact vis _ h
    · rw [q]; exact visible_refl _ _ (vis _ h)
  have sq' : (C X 2)^2 = (C Z 2)^2 := by
    rcases hz with q|q
    · rw [q,sq]
    · rw [q,C_refl,Pi.neg_apply,neg_sq,sq]
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by decide)
  have miss : ¬Active X ρ (r+j+2) := fun h => g.missing (lift _ h)
  have large : 12 ≤ r+j+2 := by
    have ns : r+j+2 ≠ 6 := fun h => g.six_cubic h sq'
    have ne : r+j+2 ≠ 8 := fun h => miss (h.symm ▸ eight)
    have nt : r+j+2 ≠ 10 := fun h => miss (h.symm ▸ ten)
    have := g.low
    have := g.order
    obtain ⟨n,hn⟩ := ev
    omega
  obtain ⟨l,r⟩ := cover _ ev large (by have := g.high;have := g.order;omega) miss
  exact g.neighbors two four (by omega) (lift _ l) (lift _ r)

assert_kernel_only Gap.six_cubic
assert_kernel_only CubicTest.midpoints
assert_kernel_only by_cubic
#print axioms by_cubic
end
end TetraStereo.Four.Midpoint
