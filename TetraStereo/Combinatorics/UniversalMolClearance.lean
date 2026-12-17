import TetraStereo.Combinatorics.UniversalMolDecalinData
import TetraStereo.Combinatorics.UniversalMolPairs
import TetraStereo.Combinatorics.UniversalPackingSegment

/-!
# Every placement respecting the decalin bands separates nonincident bonds

Only the index partition and the requested length bands are used. The
theorem is valid for any graph with this index-based law, including
extra bonds of arbitrary positive order. It does not infer chemical
types, physical tube radii or clearance for edges sharing a vertex.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDecalin
open TetraStereo.OneCenter HexagonStrip Universal.Packing

variable {m : RawMolecule} {p : Fin m.atomCount → V}

theorem injective (h : MolPairs.Holds m law p) : Function.Injective p := by
  apply MolPairs.positive_injective _ _ _ _ h
  intro i j _
  unfold law
  split
  · norm_num [Band.contains]
  split <;> norm_num [Band.closed,Band.contains]

private theorem ordered (h : MolPairs.Holds m law p) {a b : Fin m.atomCount} (ne : a ≠ b) :
    (law 0 (max a.val b.val) (m.bondOrder a b)).contains ‖p a - p b‖ := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [max_eq_right (Fin.lt_def.mp lt).le]
    exact h a b lt
  rw [max_eq_left (Fin.lt_def.mp gt).le,m.bondOrder_symm,norm_sub_rev]
  exact h b a gt

private theorem lower_sq (h : MolPairs.Holds m law p) {a b : Fin m.atomCount} (ne : a ≠ b) :
    11881/10000 ≤ ‖p a-p b‖^2 ∧
    (a.val < 10 → b.val < 10 → 9/4 ≤ ‖p a-p b‖^2) := by
  have r := ordered h ne
  unfold law at r
  split at r
  · norm_num [Band.contains] at r
    exact ⟨by nlinarith,fun _ _ => by nlinarith⟩
  split at r
  · norm_num [Band.closed,Band.contains] at r
    exact ⟨by nlinarith [r.1],fun _ _ => by nlinarith [r.1]⟩
  rename_i no
  norm_num [Band.closed,Band.contains] at r
  exact ⟨by nlinarith [r.1],fun i j => False.elim (no (max_lt i j))⟩

private theorem upper_sq (h : MolPairs.Holds m law p) {a b : Fin m.atomCount}
    (bond : 0 < m.bondOrder a b) :
    ‖p a-p b‖^2 ≤ 24649/10000 ∧
    (¬ (a.val < 10 ∧ b.val < 10) → ‖p a-p b‖^2 ≤ 12321/10000) := by
  have ne : a ≠ b := by
    intro e
    rw [e,m.bondOrder_self] at bond
    exact lt_irrefl _ bond
  have r := ordered h ne
  simp only [law,if_neg bond.ne',max_lt_iff] at r
  split at r
  · rename_i yes
    norm_num [Band.closed,Band.contains] at r
    exact ⟨by nlinarith [norm_nonneg (p a-p b),r.2],fun no => False.elim (no yes)⟩
  norm_num [Band.closed,Band.contains] at r
  exact ⟨by nlinarith [norm_nonneg (p a-p b),r.2],fun _ =>
    by nlinarith [norm_nonneg (p a-p b),r.2]⟩

variable {a b c d : Fin m.atomCount}

/-- If both bonds lie within the first ten sites, all four cross
distances have the stronger lower bound of 1.50 Å. Otherwise at least
one bond has length at most 1.11 Å. -/
theorem clearance_sq (h : MolPairs.Holds m law p)
    (ab : 0 < m.bondOrder a b) (cd : 0 < m.bondOrder c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    5277/20000 ≤ ‖(p a+s • (p b-p a))-(p c+t • (p d-p c))‖^2 := by
  obtain ⟨u,U⟩ := upper_sq h ab
  obtain ⟨v,V⟩ := upper_sq h cd
  obtain ⟨x,X⟩ := lower_sq h ac
  obtain ⟨y,Y⟩ := lower_sq h ad
  obtain ⟨z,Z⟩ := lower_sq h bc
  obtain ⟨w,W⟩ := lower_sq h bd
  have basic := segment_clearance x y z w hs ht
  by_cases i : a.val < 10 ∧ b.val < 10
  · by_cases j : c.val < 10 ∧ d.val < 10
    · have full := segment_clearance (X i.1 j.1) (Y i.1 j.2) (Z i.2 j.1) (W i.2 j.2) hs ht
      linarith only [full,u,v]
    linarith only [basic,u,V j]
  linarith only [basic,U i,v]

theorem clearance (h : MolPairs.Holds m law p)
    (ab : 0 < m.bondOrder a b) (cd : 0 < m.bondOrder c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1/2 < ‖(p a+s • (p b-p a))-(p c+t • (p d-p c))‖ := by
  nlinarith only [clearance_sq h ab cd ac ad bc bd hs ht,
    norm_nonneg ((p a+s • (p b-p a))-(p c+t • (p d-p c)))]

theorem separated (h : MolPairs.Holds m law p)
    (ab : 0 < m.bondOrder a b) (cd : 0 < m.bondOrder c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Separated (p a) (p b) (p c) (p d) := by
  intro s t hs ht eq
  have r := clearance h ab cd ac ad bc bd hs ht
  rw [eq,sub_self,norm_zero] at r
  norm_num at r

assert_kernel_only injective
assert_kernel_only clearance_sq
assert_kernel_only clearance
assert_kernel_only separated
end TetraStereo.Combinatorics.UniversalStereo.MolDecalin
