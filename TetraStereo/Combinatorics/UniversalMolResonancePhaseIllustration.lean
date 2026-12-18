import TetraStereo.Combinatorics.UniversalMolResonancePhaseWindow

/-!
# Rational isolation of the two transitions in the illustrated cut

A sign test at each of four rational points and the exact reentry
theorem locate the physical transitions without a numerical root solver.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

theorem illustrated :
    ∃ l u : ℝ, 141296685507/10^12 < l ∧ l < 141296685508/10^12 ∧
      334083663540/10^12 < u ∧ u < 334083663541/10^12 ∧
      ∀ z : ℝ, 0 < z → z < 1 →
        (GroundSpin 1 (11/20) z 0 0 ↔ z ≤ l ∨ u ≤ z) ∧
        (GroundSpin 1 (11/20) z 0 1 ↔ l ≤ z ∧ z ≤ u) := by
  have py : (11:ℝ)/20 < peak 1 :=
    ((triplet_possible 1 (11/20) (by norm_num) (by norm_num)).mp (by
      obtain ⟨a,b,_,ha,hb,_,_,one,_⟩ := example_055
      exact ⟨b,ha.trans hb,one⟩))
  obtain ⟨l,u,hl,lt,tu,hu,_,_,wins⟩ := reentry 1 (11/20) (by norm_num) (by norm_num) py
  have calc0 (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
      (0 ≤ probe 1 (11/20) z ↔ z ≤ l ∨ u ≤ z) ∧
      (probe 1 (11/20) z ≤ 0 ↔ l ≤ z ∧ z ≤ u) := by
    obtain ⟨a,b,_⟩ := wins z hz hz'
    obtain ⟨p,q,_⟩ := zero_field 1 (11/20) z (by norm_num) (by norm_num) hz
    rw [test,if_neg (not_lt.mpr hz'.le),if_neg hz'.ne'] at p q
    exact ⟨p.symm.trans a,q.symm.trans b⟩
  have a := calc0 (141296685507/10^12) (by norm_num) (by norm_num)
  have b := calc0 (141296685508/10^12) (by norm_num) (by norm_num)
  have c := calc0 (334083663540/10^12) (by norm_num) (by norm_num)
  have f := calc0 (334083663541/10^12) (by norm_num) (by norm_num)
  have left : 0 < probe 1 (11/20) (141296685507/10^12) := by
    norm_num [probe,ell,Q,P,R,d,Shift.a,Shift.b,r,max_def]
  have right : 0 < probe 1 (11/20) (334083663541/10^12) := by
    norm_num [probe,ell,Q,P,R,d,Shift.a,Shift.b,r,max_def]
  have first : probe 1 (11/20) (141296685508/10^12) < 0 := by
    norm_num [probe,ell,Q,P,R,d,Shift.a,Shift.b,r,max_def]
  have last : probe 1 (11/20) (334083663540/10^12) < 0 := by
    norm_num [probe,ell,Q,P,R,d,Shift.a,Shift.b,r,max_def]
  have lo := lt_of_not_ge fun h => first.not_ge (b.1.mpr (Or.inl h))
  have hi := lt_of_not_ge fun h => last.not_ge (c.1.mpr (Or.inr h))
  refine ⟨l,u,lt_of_not_ge ?_,lo,hi,lt_of_not_ge ?_,?_⟩
  · exact fun h => left.not_ge (a.2.mpr ⟨h,by linarith only [hi]⟩)
  · exact fun h => right.not_ge (f.2.mpr ⟨by linarith only [lo],h⟩)
  intro z hz hz'
  obtain ⟨p,q,_⟩ := wins z hz hz'
  exact ⟨p,q⟩

assert_kernel_only illustrated
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
