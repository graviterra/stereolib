import TetraStereo.Combinatorics.UniversalAtlasAlign
import TetraStereo.Combinatorics.UniversalAtlasLine

/-!
# The oriented five-site principle in three dimensions

A full squared-distance table and one shared positivity bit per ordered
quadruple allow exact assembly by restrictions to at most five sites.
This works for arbitrary label types and at every affine rank. No
genericity, complete ring cover or connected graph is assumed. In the
completion theorem both the missing distances and bits are existential.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
variable {I : Type} {D : I → I → ℝ} {cs : List (Constraint I)}
  {w : Quad I → Bool}

theorem Oriented.metric (h : Oriented D cs w 5) : MetricPose D := by
  by_cases flat : ∀ (p : I → V) (a b c : I), TableOn D p [a,b,c] → ¬ 0 < Height.area p a b c
  · exact line h.forget flat
  push Not at flat
  obtain ⟨p,a,b,c,tri,area⟩ := flat
  obtain ⟨t,e,rows,bits⟩ := h.place tri
  have pos : 0 < Height.area t a b c := by
    simpa only [Height.area,Height.gram,e a (by simp),e b (by simp),e c (by simp)] using area
  have table (i j : I) : Height.table t i j = D i j := by
    obtain ⟨u,du,_,_,bu⟩ := h [a,b,c,i,j] (by simp)
    have agree (x) (hx : x ∈ [a,b,c]) (y) (hy : y ∈ [a,b,c,i,j]) :
        Height.table t x y = Height.table u x y :=
      (rows x hx y).trans (du x ((show [a,b,c] ⊆ [a,b,c,i,j] by simp) hx) y hy).symm
    have same (x) (hx : [a,b,c,x] ⊆ [a,b,c,i,j]) :
        decide (0 < Height.vol t a b c x) = decide (0 < Height.vol u a b c x) :=
      (bits x).trans (bu ![a,b,c,x] hx).symm
    exact (Height.pair agree pos (same i (by simp)) (same j (by simp))).trans
      (du i (by simp) j (by simp))
  refine ⟨t,table,fun i j eq => ?_⟩
  by_contra ne
  have lt := (h.forget.metricData (by decide)).pos i j ne
  rw [← table,Height.table,eq] at lt
  simp at lt

theorem five_iff : Global D cs ↔ ∃ w, Oriented D cs w 5 :=
  ⟨fun g => g.oriented 5,fun ⟨_,h⟩ => h.global h.metric⟩

theorem partial_five (obs : (I → I → ℝ) → Prop) :
    (∃ p, Realizes cs p ∧ obs (fun i j => ‖p i-p j‖^2)) ↔
      ∃ D, obs D ∧ ∃ w, Oriented D cs w 5 := by
  constructor
  · rintro ⟨p,ok,test⟩
    exact ⟨_,test,five_iff.mp ⟨p,fun _ _ => rfl,ok⟩⟩
  rintro ⟨D,test,all⟩
  obtain ⟨p,eq,ok⟩ := five_iff.mpr all
  exact ⟨p,ok,by simpa only [eq] using test⟩

theorem compile_five [DecidableEq I] (xs : List I) (full : ∀ i, i ∈ xs) :
    (compile xs cs).Sat ↔ ∃ D w, Oriented D cs w 5 := by
  rw [existence_iff _ _ full]
  simpa only [and_true,true_and] using partial_five (cs := cs) (fun _ => True)

assert_kernel_only Oriented.metric
assert_kernel_only five_iff
assert_kernel_only partial_five
assert_kernel_only compile_five
end TetraStereo.Combinatorics.UniversalStereo.Atlas
