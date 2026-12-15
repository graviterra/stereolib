import TetraStereo.Combinatorics.UniversalFlipPlaneEmbeddedOptimum

/-!
# The full minimum over a four-ring distance box

For a common diagonal floor d, the sharp squared clearance starts at
zero up to L-l. A self-intersection is then possible even with both
diagonals fixed to d. Above L-l, the exact positive minimum applies
to every configuration along paths that stay within the distance bounds.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open Set

variable {l L d U W : ℝ}

/-- Squared distances between any two points on opposite edge segments. -/
def bondGaps (p : Pose) : Set ℝ :=
  {r | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
    ‖p 0 + s • (p 1-p 0) - (p 2 + t • (p 3-p 2))‖^2 = r ∨
    ‖p 1 + s • (p 2-p 1) - (p 3 + t • (p 0-p 3))‖^2 = r}

/-- Full optimum for every feasible nonnegative common diagonal floor.
Independent upper bounds do not change the minimum. -/
theorem least_clearance (hl : 0 < l) (order : l ≤ L) (hd : 0 ≤ d) (hi : d ≤ 2*L)
    (hu : d ≤ U) (hw : d ≤ W) :
    IsLeast (⋃ p : Pose, ⋃ (_ : Fits l L d U d W p), bondGaps p)
      (max 0 (clearanceSq l L d)) := by
  constructor
  · have witness : ∃ p : Pose, Fits l L d d d d p ∧ max 0 (clearanceSq l L d) ∈ bondGaps p := by
      rcases le_total d (L-l) with low|high
      · have small : l+d ≤ L := by linarith only [low]
        have cap : clearanceSq l L d ≤ 0 := by
          rw [clearanceSq,if_pos (by linarith only [low,hl])]
          linarith only [low]
        obtain ⟨p,⟨a,b,c,e,f,g⟩,mid⟩ := clearance_attained (l := l) (L := l+d) (d := d)
          (by linarith only [hd]) (by linarith) (by linarith only [hl])
        have widen {x : ℝ} (h : x ∈ Icc l (l+d)) : x ∈ Icc l L := ⟨h.1,h.2.trans small⟩
        refine ⟨p,⟨widen a,widen b,widen c,widen e,f,g⟩,1/2,by norm_num,1/2,by norm_num,
          Or.inl (mid.trans ?_)⟩
        rw [max_eq_left cap]
        ring
      obtain ⟨p,hp,s,hs,t,ht,gap⟩ := clearance_sq_attained hl order high hi
      have nonneg := (sq_nonneg _).trans gap.le
      exact ⟨p,hp,s,hs,t,ht,Or.inl (gap.trans (max_eq_right nonneg).symm)⟩
    obtain ⟨p,⟨a,b,c,e,f,g⟩,h⟩ := witness
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr
      ⟨⟨a,b,c,e,⟨f.1,f.2.trans hu⟩,⟨g.1,g.2.trans hw⟩⟩,h⟩⟩
  intro r hr
  obtain ⟨p,hp⟩ := mem_iUnion.mp hr
  obtain ⟨h,s,hs,t,ht,gap⟩ := mem_iUnion.mp hp
  have bounds := h.clearance_sq hl hs ht
  rw [min_self] at bounds
  rcases gap with rfl|rfl
  · exact max_le (sq_nonneg _) bounds.1
  exact max_le (sq_nonneg _) bounds.2

/-- The strict spread test is necessary as well as sufficient for
embedding of *every* pose with a common squared diagonal floor. -/
theorem all_embedded_iff (hl : 0 < l) (order : l ≤ L) (hd : 0 ≤ d) (hi : d ≤ 2*L)
    (hu : d ≤ U) (hw : d ≤ W) :
    (∀ p, Fits l L d U d W p → Embedded p) ↔ L-l < d := by
  refine ⟨fun safe => ?_,fun h _ hp => hp.embedded h h⟩
  by_contra! low
  have cap : clearanceSq l L d ≤ 0 := by
    rw [clearanceSq,if_pos (by linarith only [low,hl])]
    linarith only [low]
  have witness := (least_clearance hl order hd hi hu hw).1
  rw [max_eq_left cap] at witness
  obtain ⟨p,hp⟩ := mem_iUnion.mp witness
  obtain ⟨h,s,hs,t,ht,gap⟩ := mem_iUnion.mp hp
  rcases gap with g|g
  · exact (safe p h).first s t hs ht (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp g)))
  exact (safe p h).second s t hs ht (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp g)))

assert_kernel_only least_clearance
assert_kernel_only all_embedded_iff

end TetraStereo.Combinatorics.Universal.FlipPlane
