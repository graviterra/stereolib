import TetraStereo.Combinatorics.FourLawSZTriangleRecover

/-! A further one-sided obstruction from the two new mixed probes at
degree twelve. No vanishing assumption on the sixth pair sum is needed. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem triangle_twelve {F : Type*} [Field F] {x y u v w z h k l t d : F}
    (two : (2:F) ≠ 0) (diff : x^2 ≠ y^2)
    (six : h*d = 6*(x^2-y^2)) (eight : k*d = 2*(x*u-y*v))
    (ten : l*d = u^2-v^2) (xz : x*w = y*z) (twelve : t*d = 2*(u*w-v*z)) :
    (9*k^2-6*h*l)*w + 3*t*(h*u-3*k*x) = 0 := by
  have sq := triangle_square two diff six eight ten
  have aux : (h*u-3*k*x)*w = -3*t*y^2 := by
    apply mul_left_cancel₀ (mul_ne_zero two (sub_ne_zero.mpr diff))
    linear_combination (k*x*w - t*y^2) * six - h*x*w * eight +
      h*y^2 * twelve + 2*h*y*v * xz
  by_cases ne : h*u-3*k*x = 0
  · rw [ne,zero_pow (by decide : 2 ≠ 0)] at sq
    rw [ne,mul_zero,add_zero]
    rcases mul_eq_zero.mp sq.symm with zero | zero
    · rw [zero,zero_mul]
    · have y0 := sq_eq_zero_iff.mp zero
      have x0 : x ≠ 0 := fun h => diff (by rw [h,y0])
      rw [y0,zero_mul] at xz
      rw [(mul_eq_zero.mp xz).resolve_left x0,mul_zero]
  · apply mul_left_cancel₀ ne
    linear_combination (9*k^2-6*h*l)*aux + 3*t*sq

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

/-- A reference-only polynomial, valid even if the sixth pair sum is live. -/
def cubicResidual (X : Finset (ZMod p)) :=
  (9*(B X 2)^2 - 6*B X 0*B X 4)*C X 6 + 3*B X 6*(B X 0*C X 4 - 3*B X 2*C X 2)

theorem Gap.cubic_twelve (g : Gap X Y 2 2)
    (eight : Visible X Y 8) (ten : Visible X Y 10) (twelve : Visible X Y 12) :
    cubicResidual X = 0 := by
  have a := g.toAligned
  obtain ⟨early,six⟩ := scalar g.two g.pairs a.unit g.plusC g.minusC
  rw [show 2+2 = 4 by decide,show Nat.choose 4 2 = 6 by decide,Nat.cast_ofNat] at six
  have d2 : D X 2 = D Y 2 := early _ (by decide)
  have d6 : D X 6 = D Y 6 := move_zero (i := 0) a eight a.unit
    (early _ (by decide)) (C_zero g.cx) (C_zero g.cy)
  have e := mixed g.pairs 2 4 eight
  rw [d2,sub_self,mul_zero,add_zero] at e
  have t := mixed g.pairs 4 6 twelve
  rw [d6,sub_self,mul_zero,zero_add] at t
  apply triangle_twelve (v := C Y 4) (z := C Y 6) (d := D X 4-D Y 4)
    g.two (g.six_cubic rfl) _ e _ (anchors a ten d2 d6) t
  · linear_combination six
  · apply mul_left_cancel₀ g.two
    linear_combination mixed g.pairs 4 4 ten


variable {R : Type*} [CommRing R] [IsDomain R]

/-- The degree-twelve residual replaces frequency six with no square test
and with no assumption on whether the third power sum vanishes. -/
theorem by_cubic_residual (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (two : B X 2 ≠ 0) (four : B X 4 ≠ 0) (test : cubicResidual X ≠ 0)
    (eight : Active X ρ 8) (ten : Active X ρ 10) (twelve : Active X ρ 12)
    (cover : ∀ n, Even n → 14 ≤ n → n ≤ 2*X.card → ¬Active X ρ n →
      Active X ρ (n+2) ∧ Active X ρ (n+4)) : X = Y ∨ X = refl Y := by
  have a := pairs.aligned center
  have vis (n : ℕ) := transfer (n := n) ρ tie.data pairs.detectors
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have lift (n : ℕ) (h : Active X ρ n) : Visible X Z n := by
    rcases hz with q|q
    · rw [q]; exact vis _ h
    · rw [q]; exact visible_refl _ _ (vis _ h)
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by decide)
  have miss : ¬Active X ρ (r+j+2) := fun h => g.missing (lift _ h)
  have large : 14 ≤ r+j+2 := by
    have := g.low
    have := g.order
    have ns : r+j+2 ≠ 6 := by
      intro eq
      obtain rfl : r = 2 := by omega
      obtain rfl : j = 2 := by omega
      exact test (g.cubic_twelve (lift _ eight) (lift _ ten) (lift _ twelve))
    have ne : r+j+2 ≠ 8 := fun h => miss (h.symm ▸ eight)
    have nt : r+j+2 ≠ 10 := fun h => miss (h.symm ▸ ten)
    have nw : r+j+2 ≠ 12 := fun h => miss (h.symm ▸ twelve)
    obtain ⟨n,hn⟩ := ev
    omega
  obtain ⟨l,r⟩ := cover _ ev large (by have := g.high;have := g.order;omega) miss
  exact g.neighbors two four (by omega) (lift _ l) (lift _ r)

assert_kernel_only triangle_twelve
assert_kernel_only Gap.cubic_twelve
assert_kernel_only by_cubic_residual
#print axioms Gap.cubic_twelve
#print axioms by_cubic_residual
end
end TetraStereo.Four.Midpoint
