import TetraStereo.Combinatorics.FourLawSZShiftSym

/-! Cancellation before reducing to the prime field. The coefficient domain R can
be a cyclotomic integer ring. No inverse to a reduced coefficient is required. -/

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {n : ℕ}
variable {R : Type*} [CommRing R] [IsDomain R]

abbrev Six (K : Type) := (K × K) × (K × K) × (K × K)

def tuples (X : Finset (ZMod p)) :=
  (X ×ˢ X) ×ˢ (X ×ˢ X) ×ˢ (X ×ˢ X)

def act (a u : ZMod p) (z : Six (ZMod p)) : Six (ZMod p) :=
  ((a+z.1.1*u,a+z.1.2*u),(a+z.2.1.1*u,a+z.2.1.2*u),(a+z.2.2.1*u,a+z.2.2.2*u))

/-- Equality of the six-site affine invariant sums on marks. -/
def SixData (X Y : Finset (ZMod p)) (R : Type*) [CommRing R] : Prop :=
  ∀ W : Six (ZMod p) → R, (∀ a u, u ≠ 0 → ∀ z, W (act a u z) = W z) →
    (∑ z ∈ tuples X, W z) = ∑ z ∈ tuples Y, W z

def detector (X : Finset (ZMod p)) (v : ZMod p → R) :=
  ∑ x ∈ X, ∑ y ∈ X, v (x-y)

/-- A pair coefficient at the opposite index, with a reduction of its
reciprocal character. The nonzero test occurs in R. -/
def Active (X : Finset (ZMod p)) (ρ : R →+* ZMod p) (n : ℕ) : Prop :=
  ∃ w v : ZMod p → R, (∀ t, ρ (w t) = t^n) ∧
    (∀ t u, u ≠ 0 → w (t*u) = w t * w u) ∧
    (∀ t u, u ≠ 0 → v (t*u) = v t * v u) ∧
    (∀ u, u ≠ 0 → w u * v u = 1) ∧ detector X v ≠ 0

/-- The only denominator needed is the midpoint difference. Its square is
a factor of the desired monomial, so the zero chart needs no exception. -/
def lift4 (w : ZMod p → R) (i j : ℕ) (a c d e : ZMod p) : R :=
  let m := a+c-(d+e)
  w m * (((a-c)/m).val : R)^i * (((d-e)/m).val : R)^j

omit [IsDomain R] in
theorem lift4_scale (w : ZMod p → R) (i j : ℕ)
    (hw : ∀ t u, u ≠ 0 → w (t*u) = w t * w u)
    (s u : ZMod p) (hu : u ≠ 0) (a c d e : ZMod p) :
    lift4 w i j (s+a*u) (s+c*u) (s+d*u) (s+e*u) = lift4 w i j a c d e * w u := by
  unfold lift4
  dsimp only
  rw [show s+a*u+(s+c*u)-(s+d*u+(s+e*u))=(a+c-(d+e))*u by ring,
      show s+a*u-(s+c*u)=(a-c)*u by ring, show s+d*u-(s+e*u)=(d-e)*u by ring,
      hw _ _ hu, mul_div_mul_right _ _ hu, mul_div_mul_right _ _ hu]
  ring

omit [IsDomain R] in
theorem reduce4 (ρ : R →+* ZMod p) (w : ZMod p → R) (i j : ℕ)
    (hw : ∀ t, ρ (w t) = t^(i+j+2)) (a c d e : ZMod p) :
    ρ (lift4 w i j a c d e) = (a-c)^i * (d-e)^j * (a+c-(d+e))^2 := by
  unfold lift4
  simp only [map_mul, map_pow, hw, map_natCast, ZMod.natCast_zmod_val]
  generalize a+c-(d+e) = m
  by_cases h : m = 0
  · simp [h, pow_add]
  calc
    _ = ((a-c)/m*m)^i * ((d-e)/m*m)^j * m^2 := by
      rw [pow_add, pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]

def total4 (X : Finset (ZMod p)) (w : ZMod p → R) (i j : ℕ) : R :=
  ∑ a ∈ X, ∑ c ∈ X, ∑ d ∈ X, ∑ e ∈ X, lift4 w i j a c d e

theorem transfer (ρ : R →+* ZMod p) (tie : SixData X Y R)
    (aligned : ∀ v : ZMod p → R, detector X v = detector Y v)
    (active : Active X ρ n) : Visible X Y n := by
  intro i j eq
  subst n
  obtain ⟨w,v,red,hw,hv,inv,nz⟩ := active
  let W (z : Six (ZMod p)) :=
    lift4 w i j z.1.1 z.1.2 z.2.1.1 z.2.1.2 * v (z.2.2.1-z.2.2.2)
  have weight (s u : ZMod p) (hu : u ≠ 0) (z : Six (ZMod p)) :
      W (act s u z) = W z := by
    simp only [W,act]
    rw [lift4_scale w i j hw s u hu,
      show s+z.2.2.1*u-(s+z.2.2.2*u)=(z.2.2.1-z.2.2.2)*u by ring, hv _ _ hu,
      mul_mul_mul_comm, inv _ hu, mul_one]
  have prod (Z : Finset (ZMod p)) :
      (∑ z ∈ tuples Z, W z) = total4 Z w i j * detector Z v := by
    simp only [tuples,sum_product,W,total4,detector,sum_mul]
    simp only [mul_sum]
  have t := tie W weight
  rw [prod,prod,← aligned v] at t
  have h := congrArg ρ (mul_right_cancel₀ nz t)
  simpa only [total4,map_sum,reduce4 ρ w i j red,four] using h

theorem recover_six (ρ : R →+* ZMod p) (tie : SixData X Y R)
    (pairs : ∀ v : ZMod p → R, detector X v = detector Y v) (a : Aligned X Y)
    (two : B X 2 ≠ 0) (four : B X 4 ≠ 0)
    (six : Active X ρ 6) (eight : Active X ρ 8)
    (cover : ∀ n, Even n → 10 ≤ n → n ≤ 2*X.card → ¬Active X ρ n →
      Active X ρ (n+2) ∧ Active X ρ (n+4)) : X = Y ∨ X = refl Y := by
  have vis (n : ℕ) := transfer (n := n) ρ tie pairs
  refine recover a two four (vis _ six) (vis _ eight) ?_
  intro n ev low high gap
  obtain ⟨l,r⟩ := cover n ev low high (fun h => gap (vis _ h))
  exact ⟨vis _ l, vis _ r⟩

assert_kernel_only transfer
assert_kernel_only recover_six

end
end TetraStereo.Four.Midpoint
