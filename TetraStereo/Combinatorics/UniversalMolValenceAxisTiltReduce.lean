import TetraStereo.Combinatorics.UniversalMolValenceAxisTiltScale

/-! # Exact elimination at all angular thresholds -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal (Expr Formula)
open MolQuery (PointMap Rows)

private theorem rescale_four (a l s r t x y : V) (q : ℝ)
    (hs : ∃ c : ℝ, 0 < c ∧ s = c • x) (ht : ∃ c : ℝ, 0 < c ∧ t = c • y) :
    Good a (![l,s,r,t] : Fin 4 → V) q ↔ Good a ![l,x,r,y] q := by
  refine rescale a q ?_
  intro i
  fin_cases i
  · exact ⟨1,one_pos,(one_smul ℝ l).symm⟩
  · exact hs
  · exact ⟨1,one_pos,(one_smul ℝ r).symm⟩
  · exact ht

theorem eliminate (q : ℝ) (g : Geometry) {a l s r t : V} {u v : Option V}
    (hs : Side a l u s) (ht : Side (-a) r v t) :
    Good a (normals g a l s r t) q ↔ Reduced q g a l r u v := by
  unfold Reduced normals
  exact rescale_four a _ _ _ _ _ _ q (left_scale hs) (right_scale g ht)

theorem possible_iff (q : ℝ) (g : Geometry) (a l r : V) (u v : Option V) :
    Possible q g a l r u v ↔ Reduced q g a l r u v := by
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    exact (eliminate q g hs ht).mp h
  intro h
  obtain ⟨s,hs⟩ := side_exists a l u
  obtain ⟨t,ht⟩ := side_exists (-a) r v
  exact ⟨s,t,hs,ht,(eliminate q g hs ht).mpr h⟩

theorem all_completions (q : ℝ) (g : Geometry) (a l r : V) (u v : Option V) :
    Possible q g a l r u v ↔
      ∀ s t, Side a l u s → Side (-a) r v t → Good a (normals g a l s r t) q := by
  refine ⟨fun h _ _ hs ht => (eliminate q g hs ht).mpr ((possible_iff q g a l r u v).mp h),fun h => ?_⟩
  obtain ⟨s,hs⟩ := side_exists a l u
  obtain ⟨t,ht⟩ := side_exists (-a) r v
  exact ⟨s,t,hs,ht,h _ _ hs ht⟩

assert_kernel_only eliminate
assert_kernel_only possible_iff
assert_kernel_only all_completions

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
