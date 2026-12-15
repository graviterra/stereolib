import TetraStereo.Combinatorics.UniversalPackingSegmentRatio

/-!
# Exact threshold for heterogeneous radii

When lengths are measured in units of the smallest allowed radius,
the universal guarantee fails first for two perpendicular bonds.
The radii are R,R on one bond and 1,1 on the other at the crossing
threshold. For small stretch factors, the minimum positive clearance
is instead attained with four unit radii.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {R γ l : ℝ}

/-- Two extremal radius patterns suffice to attain the sharp bound. -/
theorem radius_example (hr : 1 ≤ R) (hg : 0 ≤ γ) :
    ∃ (a b c d : V) (x : ℝ), (x = 1 ∨ x = R) ∧ RadiusBounds R γ a b c d x x 1 1 ∧
      ‖(a+(1/2:ℝ) • (b-a))-(c+(1/2:ℝ) • (d-c))‖^2 = radiusGap R γ := by
  obtain ⟨x,hx,h⟩ : ∃ x : ℝ, (x = 1 ∨ x = R) ∧
      (x+1)^2-γ^2*(x^2+1) ≤ radiusGap R γ := by
    unfold radiusGap
    rcases le_total (4 - 2*γ^2) ((R+1)^2 - γ^2*(R^2+1)) with h|h
    · rw [min_eq_left h]
      exact ⟨1,Or.inl rfl,le_trans (le_of_eq (by ring)) (le_max_right _ _)⟩
    rw [min_eq_right h]
    exact ⟨R,Or.inr rfl,le_max_right _ _⟩
  have hrx : x ∈ Set.Icc (1:ℝ) R := by
    rcases hx with rfl|rfl
    · exact ⟨le_rfl,hr⟩
    exact ⟨hr,le_rfl⟩
  have xp : 0 < x := zero_lt_one.trans_le hrx.1
  let z := Real.sqrt (radiusGap R γ)
  have zz : z^2 = radiusGap R γ := Real.sq_sqrt (le_max_left _ _)
  obtain ⟨a,b,c,d,ab,cd,i,j,k,m,hit⟩ := segment_example (γ*x) γ z
  have cross : ∀ {n : ℝ}, 0 ≤ n → n^2 = (γ*x)^2+γ^2+z^2 → x+1 ≤ n := by
    intro n hn en
    exact le_of_sq_le_sq (by linarith only [en,h,zz]) hn
  refine ⟨a,b,c,d,x,hx,⟨hrx,hrx,⟨le_rfl,hr⟩,⟨le_rfl,hr⟩,?_,?_,
    cross (norm_nonneg _) i,cross (norm_nonneg _) j,
    cross (norm_nonneg _) k,cross (norm_nonneg _) m⟩,hit.trans zz⟩
  · exact le_of_sq_le_sq (by rw [ab]; exact le_of_eq (by ring)) (by positivity)
  exact le_of_sq_le_sq (by rw [cd]; exact le_of_eq (by ring)) (by positivity)

theorem radius_optimal (hr : 1 ≤ R) (hg : 0 ≤ γ) :
    (∀ (a b c d : V) (x y z w s t : ℝ), RadiusBounds R γ a b c d x y z w →
      s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
      l ≤ ‖(a+s • (b-a))-(c+t • (d-c))‖^2) ↔ l ≤ radiusGap R γ := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,x,_,bounds,hit⟩ := radius_example hr hg
    have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    exact (h a b c d x x 1 1 _ _ bounds half half).trans_eq hit
  intro lim _ _ _ _ _ _ _ _ _ _ bounds hs ht
  exact lim.trans (bounds.clearance hs ht)

theorem radius_pos_iff : 0 < radiusGap R γ ↔ γ^2 < (R+1)^2/(R^2+1) := by
  rw [radiusGap,lt_max_iff,lt_min_iff,lt_div_iff₀ (by positivity)]
  constructor
  · rintro (bad | ⟨_,h⟩)
    · exact False.elim (lt_irrefl _ bad)
    exact sub_pos.mp h
  intro h
  have two : γ^2 < 2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ R^2+1)
    linarith only [h,sq_nonneg (R-1)]
  exact Or.inr ⟨by linarith only [two],sub_pos.mpr h⟩

theorem RadiusBounds.separated {a b c d : V} {x y z w : ℝ}
    (bounds : RadiusBounds R γ a b c d x y z w) (lt : γ^2 < (R+1)^2/(R^2+1)) :
    UniversalStereo.Separated a b c d := by
  intro s t hs ht hit
  have h := (radius_pos_iff.mpr lt).trans_le (bounds.clearance hs ht)
  rw [hit,sub_self,norm_zero] at h
  norm_num at h

theorem radius_separation_iff (hr : 1 ≤ R) (hg : 0 ≤ γ) :
    (∀ (a b c d : V) (x y z w : ℝ), RadiusBounds R γ a b c d x y z w →
      UniversalStereo.Separated a b c d) ↔ γ^2 < (R+1)^2/(R^2+1) := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,x,_,bounds,hit⟩ := radius_example hr hg
    have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    rw [← radius_pos_iff,← hit]
    exact sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (h a b c d x x 1 1 bounds _ _ half half)))
  intro lt _ _ _ _ _ _ _ _ bounds
  exact bounds.separated lt

assert_kernel_only radius_example
assert_kernel_only radius_optimal
assert_kernel_only radius_pos_iff
assert_kernel_only RadiusBounds.separated
assert_kernel_only radius_separation_iff
end TetraStereo.Combinatorics.Universal.Packing
