import TetraStereo.Combinatorics.FourLawSZShiftEight
import TetraStereo.Combinatorics.FourLawSZShiftFinal

/-! Use the weight twelve detector a second time on a repeated mark.
The fourth root slot is summed freely and its multiplicity cancelled in the field. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}
variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem reduceVdm (ρ : R →+* ZMod p) (w : ZMod p → R)
    (hw : ∀ t, ρ (w t) = t^12) (a b c : ZMod p) :
    ρ (lift4 w 4 4 a c b c) = (a-b)^4*(b-c)^4*(c-a)^4 := by
  unfold lift4
  simp only [map_mul, map_pow, hw, map_natCast, ZMod.natCast_zmod_val]
  rw [show a+c-(b+c)=a-b by ring]
  by_cases h : a-b = 0
  · simp [h]
  calc
    _ = ((a-c)/(a-b)*(a-b))^4 * ((b-c)/(a-b)*(a-b))^4 * (a-b)^4 := by ring
    _ = _ := by rw [div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]; ring

theorem transferVdm (ρ : R →+* ZMod p) (tie : SixData X Y R)
    (aligned : ∀ v : ZMod p → R, detector X v = detector Y v)
    (a : Aligned X Y) (active : Active X ρ 12) : Vdm X = Vdm Y := by
  obtain ⟨w,v,red,hw,hv,inv,nz⟩ := active
  let W (z : Six (ZMod p)) :=
    lift4 w 4 4 z.1.1 z.2.1.1 z.1.2 z.2.1.1 * v (z.2.2.1-z.2.2.2)
  have weight (s u : ZMod p) (hu : u ≠ 0) (z : Six (ZMod p)) :
      W (act s u z) = W z := by
    simp only [W,act]
    rw [lift4_scale w 4 4 hw s u hu,
      show s+z.2.2.1*u-(s+z.2.2.2*u)=(z.2.2.1-z.2.2.2)*u by ring, hv _ _ hu,
      mul_mul_mul_comm, inv _ hu, mul_one]
  let total (Z : Finset (ZMod p)) :=
    ∑ a ∈ Z, ∑ b ∈ Z, ∑ c ∈ Z, ∑ _d ∈ Z, lift4 w 4 4 a c b c
  have prod (Z : Finset (ZMod p)) :
      (∑ z ∈ tuples Z, W z) = total Z * detector Z v := by
    simp only [tuples,sum_product,W,total,detector,sum_mul]
    simp only [mul_sum]
  have t := tie W weight
  rw [prod,prod,← aligned v] at t
  have h := congrArg ρ (mul_right_cancel₀ nz t)
  simp only [total,map_sum,reduceVdm ρ w red] at h
  simp only [sum_const,nsmul_eq_mul,← mul_sum,a.size] at h
  have e := a.nz
  rw [a.size] at e
  exact mul_left_cancel₀ e h

theorem by_neighbors (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (two : B X 2 ≠ 0) (four : B X 4 ≠ 0) (six : Active X ρ 6)
    (cover : ∀ n, Even n → 8 ≤ n → n ≤ 2*X.card → ¬Active X ρ n →
      Active X ρ (n+2) ∧ Active X ρ (n+4)) : X = Y ∨ X = refl Y := by
  have vis (n : ℕ) := transfer (n := n) ρ tie.data pairs.detectors
  have a := pairs.aligned center
  refine recover_boundary a two four (vis _ six) ?_ ?_
  · intro high miss
    exact transferVdm ρ tie.data pairs.detectors a
      (cover 8 ⟨4,rfl⟩ le_rfl high (fun h => miss (vis _ h))).2
  · intro n ev low high miss
    obtain ⟨l,r⟩ := cover n ev low high (fun h => miss (vis _ h))
    exact ⟨vis _ l, vis _ r⟩

assert_kernel_only transferVdm
assert_kernel_only by_neighbors
#print axioms by_neighbors

end
end TetraStereo.Four.Midpoint
