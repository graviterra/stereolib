import TetraStereo.Combinatorics.UniversalPackingSegment

/-!
# Equality cases in the segment clearance estimate

For nondegenerate bonds, attaining the lower bound forces the closest
points to be midpoints. All four cross distances agree, and the two
bond directions are perpendicular. At the critical endpoint distance
there is a crossing exactly when all four bounds are tight.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d : E} {l s t : ℝ}

theorem cross_dot (a b c d : E) :
    2*⟪b-a,d-c⟫_ℝ = ‖a-d‖^2+‖b-c‖^2-‖a-c‖^2-‖b-d‖^2 := by
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem segment_equality_iff (ab : a ≠ b) (cd : c ≠ d)
    (ac : l ≤ ‖a-c‖^2) (ad : l ≤ ‖a-d‖^2) (bc : l ≤ ‖b-c‖^2) (bd : l ≤ ‖b-d‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(a+s • (b-a))-(c+t • (d-c))‖^2 = l-(‖a-b‖^2+‖c-d‖^2)/4 ↔
      s = 1/2 ∧ t = 1/2 ∧ ‖a-c‖^2 = l ∧ ‖a-d‖^2 = l ∧ ‖b-c‖^2 = l ∧ ‖b-d‖^2 = l := by
  have var := segment_variance a b c d s t
  constructor
  · intro eq
    have both : ((s-1/2)*‖a-b‖)^2 + ((t-1/2)*‖c-d‖)^2 ≤ 0 := by
      linarith only [eq,segment_bound ac ad bc bd hs ht]
    have su : (s-1/2)*‖a-b‖ = 0 := by nlinarith only [both,sq_nonneg ((t-1/2)*‖c-d‖)]
    have tv : (t-1/2)*‖c-d‖ = 0 := by nlinarith only [both,sq_nonneg ((s-1/2)*‖a-b‖)]
    have i := sub_eq_zero.mp ((mul_eq_zero.mp su).resolve_right
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab)))
    have j := sub_eq_zero.mp ((mul_eq_zero.mp tv).resolve_right
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr cd)))
    rw [eq,i,j] at var
    exact ⟨i,j,by linarith,by linarith,by linarith,by linarith⟩
  rintro ⟨i,j,u,v,w,z⟩
  rw [u,v,w,z] at var
  subst s t
  linarith only [var]

theorem segment_rigid (ab : a ≠ b) (cd : c ≠ d)
    (critical : l = (‖a-b‖^2+‖c-d‖^2)/4)
    (ac : l ≤ ‖a-c‖^2) (ad : l ≤ ‖a-d‖^2) (bc : l ≤ ‖b-c‖^2) (bd : l ≤ ‖b-d‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (meet : a+s • (b-a) = c+t • (d-c)) :
    s = 1/2 ∧ t = 1/2 ∧ ⟪b-a,d-c⟫_ℝ = 0 ∧
      ‖a-c‖^2 = l ∧ ‖a-d‖^2 = l ∧ ‖b-c‖^2 = l ∧ ‖b-d‖^2 = l := by
  obtain ⟨i,j,u,v,w,z⟩ := (segment_equality_iff ab cd ac ad bc bd hs ht).mp
    (by rw [meet,sub_self,norm_zero,critical]; ring)
  exact ⟨i,j,by linarith only [cross_dot a b c d,u,v,w,z],u,v,w,z⟩

theorem critical_separated_iff {a b c d : V} (ab : a ≠ b) (cd : c ≠ d)
    (critical : l = (‖a-b‖^2+‖c-d‖^2)/4)
    (ac : l ≤ ‖a-c‖^2) (ad : l ≤ ‖a-d‖^2) (bc : l ≤ ‖b-c‖^2) (bd : l ≤ ‖b-d‖^2) :
    UniversalStereo.Separated a b c d ↔
      l < ‖a-c‖^2 ∨ l < ‖a-d‖^2 ∨ l < ‖b-c‖^2 ∨ l < ‖b-d‖^2 := by
  constructor
  · intro h
    by_contra! bad
    have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have eq := (segment_equality_iff ab cd ac ad bc bd half half).mpr
      ⟨rfl,rfl,le_antisymm bad.1 ac,le_antisymm bad.2.1 ad,le_antisymm bad.2.2.1 bc,
        le_antisymm bad.2.2.2 bd⟩
    rw [critical,sub_self,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at eq
    exact h _ _ half half eq
  intro lt s t hs ht hit
  obtain ⟨_,_,_,u,v,w,z⟩ := segment_rigid ab cd critical ac ad bc bd hs ht hit
  rcases lt with e|e|e|e <;> linarith

assert_kernel_only cross_dot
assert_kernel_only segment_equality_iff
assert_kernel_only segment_rigid
assert_kernel_only critical_separated_iff
end TetraStereo.Combinatorics.Universal.Packing
