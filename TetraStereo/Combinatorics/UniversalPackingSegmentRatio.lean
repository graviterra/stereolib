import TetraStereo.Combinatorics.UniversalPackingSegmentRadii

/-!
# Extremal radii for a universal clearance guarantee

Take the smallest allowed radius as one unit. If a positive lower
bound holds for the pairs (1,1) and (1,R), it holds for all pairs
in the square [1,R]². Scaling down the smaller radius to one
reduces the problem to a quadratic on an interval.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {R γ l x z : ℝ}

def radiusGap (R γ : ℝ) : ℝ :=
  max 0 (min (4 - 2*γ^2) ((R+1)^2 - γ^2*(R^2+1)))

private theorem ordered_pair (hl : 0 ≤ l) (lo : l ≤ 4 - 2*γ^2)
    (hi : l ≤ (R+1)^2 - γ^2*(R^2+1)) (hx : 1 ≤ x) (hxz : x ≤ z) (hz : z ≤ R) :
    l+γ^2*(x^2+z^2) ≤ (x+z)^2 := by
  have xp : 0 < x := by linarith
  have lower : l ≤ l*x^2 := le_mul_of_one_le_right hl (by nlinarith)
  have one : 0 ≤ (4 - 2*γ^2 - l)*x^2 := mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg _)
  rcases le_total (γ^2) 1 with g|g
  · linarith only [one,lower,mul_nonneg (sub_nonneg.mpr g)
      (sub_nonneg.mpr (pow_le_pow_left₀ xp.le hxz 2)),mul_nonneg xp.le (sub_nonneg.mpr hxz)]
  rcases (hx.trans (hxz.trans hz)).eq_or_lt with r|r
  · have xz : x = z := by linarith
    rw [← xz]
    linarith only [one,lower]
  have u : 0 ≤ R*x-z := by nlinarith
  have v := sub_nonneg.mpr hxz
  suffices l*x^2+γ^2*(x^2+z^2) ≤ (x+z)^2 by linarith only [lower,this]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr r)
  linear_combination (mul_nonneg (mul_nonneg u xp.le) (sub_nonneg.mpr lo)) +
    (mul_nonneg (mul_nonneg v xp.le) (sub_nonneg.mpr hi)) +
    (mul_nonneg (sub_nonneg.mpr r.le) (mul_nonneg (mul_nonneg u v) (sub_nonneg.mpr g)))

theorem radius_pair (hl : 0 ≤ l) (lo : l ≤ 4 - 2*γ^2)
    (hi : l ≤ (R+1)^2 - γ^2*(R^2+1)) (hx : x ∈ Set.Icc (1:ℝ) R)
    (hz : z ∈ Set.Icc (1:ℝ) R) : l+γ^2*(x^2+z^2) ≤ (x+z)^2 := by
  rcases le_total x z with e | e
  · exact ordered_pair hl lo hi hx.1 e hz.2
  rw [add_comm x z,add_comm (x^2)]
  exact ordered_pair hl lo hi hz.1 e hx.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bond lengths are capped by γ times the endpoint radius sum.
Across bonds, the open balls must be disjoint. -/
structure RadiusBounds (R γ : ℝ) (a b c d : E) (x y z w : ℝ) : Prop where
  hx : x ∈ Set.Icc (1:ℝ) R
  hy : y ∈ Set.Icc (1:ℝ) R
  hz : z ∈ Set.Icc (1:ℝ) R
  hw : w ∈ Set.Icc (1:ℝ) R
  ab : ‖a-b‖ ≤ γ*(x+y)
  cd : ‖c-d‖ ≤ γ*(z+w)
  ac : x+z ≤ ‖a-c‖
  ad : x+w ≤ ‖a-d‖
  bc : y+z ≤ ‖b-c‖
  bd : y+w ≤ ‖b-d‖

theorem RadiusBounds.clearance {a b c d : E} {y w s t : ℝ}
    (h : RadiusBounds R γ a b c d x y z w)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    radiusGap R γ ≤ ‖(a+s • (b-a))-(c+t • (d-c))‖^2 := by
  unfold radiusGap
  apply max_le (sq_nonneg _)
  generalize hh : min (4 - 2*γ^2) ((R+1)^2 - γ^2*(R^2+1)) = l
  rcases le_total l 0 with e|e
  · exact e.trans (sq_nonneg _)
  have ⟨lo,hi⟩ := le_min_iff.mp hh.ge
  have cross : ∀ {u v m : ℝ}, u ∈ Set.Icc (1:ℝ) R → v ∈ Set.Icc (1:ℝ) R →
      u+v ≤ m → l+γ^2*(u^2+v^2) ≤ m^2 := by
    intro u v m hu hv hm
    exact (radius_pair e lo hi hu hv).trans
      (pow_le_pow_left₀ (by linarith [hu.1,hv.1]) hm 2)
  have ab := pow_le_pow_left₀ (norm_nonneg _) h.ab 2
  have cd := pow_le_pow_left₀ (norm_nonneg _) h.cd 2
  rw [mul_pow] at ab cd
  exact (le_add_of_nonneg_right (by positivity)).trans (radii_clearance ab cd
    (cross h.hx h.hz h.ac) (cross h.hx h.hw h.ad)
    (cross h.hy h.hz h.bc) (cross h.hy h.hw h.bd) hs ht)

assert_kernel_only radius_pair
assert_kernel_only RadiusBounds.clearance
end
end TetraStereo.Combinatorics.Universal.Packing
