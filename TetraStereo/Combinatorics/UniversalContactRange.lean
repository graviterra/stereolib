import TetraStereo.Combinatorics.UniversalFlipFanPassage

/-!
# No overshoot of a squared contact distance

On an affine sweep of the shared squared length, a positive repeated
contact value forces that sweep to be constant. The remaining contact
equation is a quadratic with at most two roots. An excursion outside
the endpoint range would give both a positive repeated value and three
distinct roots, by the intermediate value theorem.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set
open scoped unitInterval

private theorem excursion {d : I → ℝ} (cd : Continuous d) (nn : ∀ t, 0 ≤ d t)
    (t : I) (outside : d t ∉ uIcc (d 0) (d 1)) :
    ∃ u v : I, u ≠ v ∧ d u = d v ∧ 0 < d u ∧
      d t ≠ d 0 ∧ d t ≠ d u ∧ d u ≠ d 0 := by
  have middle : ∃ r : ℝ, 0 < r ∧ d t ≠ r ∧ r ≠ d 0 ∧
      r ∈ uIcc (d 0) (d t) ∧ r ∈ uIcc (d t) (d 1) := by
    change ¬ (min (d 0) (d 1) ≤ d t ∧ d t ≤ max (d 0) (d 1)) at outside
    rcases not_and_or.mp outside with low|high
    · obtain ⟨r,hr,hr'⟩ := exists_between (lt_of_not_ge low)
      obtain ⟨l,h⟩ := lt_min_iff.mp hr'
      exact ⟨r,(nn t).trans_lt hr,hr.ne,l.ne,
        mem_uIcc_of_ge hr.le l.le,mem_uIcc_of_le hr.le h.le⟩
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_of_not_ge high)
    obtain ⟨l,h⟩ := max_lt_iff.mp hr
    exact ⟨r,(nn 0).trans_lt l,hr'.ne',l.ne',
      mem_uIcc_of_le l.le hr'.le,mem_uIcc_of_ge h.le hr'.le⟩
  obtain ⟨r,pos,nt,nz,left,right⟩ := middle
  obtain ⟨u,hu,du⟩ := intermediate_value_uIcc (a := 0) (b := t) cd.continuousOn left
  obtain ⟨v,hv,dv⟩ := intermediate_value_uIcc (a := t) (b := 1) cd.continuousOn right
  rw [uIcc_of_le unitInterval.nonneg'] at hu
  rw [uIcc_of_le unitInterval.le_one'] at hv
  have ne : u ≠ v := by
    rintro rfl
    exact nt ((hv.1.antisymm hu.2) ▸ du)
  have diff : d t ≠ d 0 := fun eq => outside (eq.symm ▸ left_mem_uIcc)
  exact ⟨u,v,ne,du.trans dv.symm,du.symm ▸ pos,diff,du.symm ▸ nt,du.symm ▸ nz⟩

theorem distance_range {d : I → ℝ} {x y a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (cd : Continuous d) (nn : ∀ t, 0 ≤ d t)
    (ht : ∀ t : I, (1-(t:ℝ))*x+(t:ℝ)*y < 4)
    (circle : ∀ t : I, (4-((1-(t:ℝ))*x+(t:ℝ)*y))*(4*a*b-(a+b-d t)^2) = 4*a*b*d t)
    (t : I) : d t ∈ uIcc (d 0) (d 1) := by
  by_contra outside
  obtain ⟨u,v,ne,same,pos,distinct,other,third⟩ := excursion cd nn t outside
  have nz : 4*a*b-(a+b-d u)^2 ≠ 0 := by
    intro zero
    have e := circle u
    rw [zero,mul_zero] at e
    exact (show 0 < 4*a*b*d u by positivity).ne e
  have ev := circle v
  rw [← same] at ev
  have forced := mul_right_cancel₀ nz ((circle u).trans ev.symm)
  have uv : (u : ℝ) ≠ v := fun h => ne (Subtype.ext h)
  have xy : x = y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr uv)
    linarith only [forced]
  have s (w : I) : (1-(w:ℝ))*x+(w:ℝ)*y = x := by rw [xy]; ring
  have cap : x < 4 := (s 0) ▸ ht 0
  have fixed (w : I) : (4-x)*(4*a*b-(a+b-d w)^2) = 4*a*b*d w := by
    simpa only [s w] using circle w
  have roots {i j : I} (different : d i ≠ d j) :
      (4-x)*(2*(a+b)-d i-d j) = 4*a*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr different)
    linear_combination fixed i - fixed j
  have eq := mul_left_cancel₀ (sub_pos.mpr cap).ne' ((roots distinct).trans (roots other).symm)
  exact third (by linarith only [eq])

assert_kernel_only distance_range

end TetraStereo.Combinatorics.Universal.Flip.Fan
