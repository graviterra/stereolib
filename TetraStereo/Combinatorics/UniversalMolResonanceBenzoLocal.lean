import TetraStereo.Combinatorics.UniversalMolResonanceBenzo
import TetraStereo.Combinatorics.UniversalMolResonanceReadMany

/-!
# A fixed pair of sites distinguishes the two superpositions

Left sites 4 and 5 are carbons 8 and 10 in zero-based source order.
They are the two partners of right site 4 in P and R. In P and S,
the bit on left site 4 can be flipped independently of site 5.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv

noncomputable def localReading (A : Perm Site) (x y : ℝ) :=
  read (overlap P A) (diagonal P A (differing 4 5)) x y

theorem two_site :
    diagonal P R (differing 4 5) = ⟨1/2,0,1/2⟩ ∧
    diagonal P S (differing 4 5) = ⟨1/2,1/2048,1/2⟩ := by
  have h : (4 : Site) ≠ 5 := by decide
  refine ⟨same_side P R 4 h, ?_⟩
  let v := fun j : Site => decide (j = 4)
  have hv : v ∘ P = v ∘ S := by
    funext i
    exact (show ∀ i, v (P i) = v (S i) by decide +kernel) i
  have cross := differing_eq P S 4 5 v hv (by decide)
  rw [diagonal,baseline P 4 5 h,baseline S 4 5 h,cross,identical.2.2.2.2.1]
  norm_num

/-- Both normalizing masses agree, so the gap persists for any shared
choice of real coefficients with nonzero product. -/
theorem two_site_gap (x y : ℝ) :
    localReading S x y - localReading R x y =
      (x*y/1024) / mass (1/1024) x y := by
  rw [localReading,localReading,two_site.1,two_site.2,
    identical.2.2.2.1,identical.2.2.2.2.1]
  simp only [read,← sub_div]
  ring

theorem S_baseline {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    localReading S x y = 1/2 := by
  have pos := mass_pos (s := 1/1024) (by norm_num) h
  rw [localReading,two_site.2,identical.2.2.2.2.1,read,div_eq_iff pos.ne']
  simp only [mass]
  ring

/-- The coefficients for S can vary independently. Only a single
matching in the P,R family can reproduce the P,S reading. -/
theorem equal_iff {x y u v : ℝ} (h : x ≠ 0 ∨ y ≠ 0) (k : u ≠ 0 ∨ v ≠ 0) :
    localReading S u v = localReading R x y ↔ x = 0 ∨ y = 0 := by
  have pos := mass_pos (s := 1/1024) (by norm_num) h
  rw [S_baseline k,← S_baseline h,← sub_eq_zero,two_site_gap,div_eq_zero_iff]
  rw [or_iff_left pos.ne']
  simp

theorem two_site_equal_sum :
    localReading R 1 1 = 512/1025 ∧ localReading S 1 1 = 1/2 ∧
    localReading S 1 1 - localReading R 1 1 = 1/2050 := by
  norm_num [localReading,two_site.1,two_site.2,
    identical.2.2.2.1,identical.2.2.2.2.1,read,mass]

assert_kernel_only two_site
assert_kernel_only two_site_gap
assert_kernel_only S_baseline
assert_kernel_only equal_iff
assert_kernel_only two_site_equal_sum
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
