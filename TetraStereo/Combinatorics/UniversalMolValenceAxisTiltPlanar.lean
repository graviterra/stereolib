import TetraStereo.Combinatorics.UniversalMolValenceAxisTiltReduce

/-! # A squared angular threshold of one recovers the planar compiler -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal (Expr Formula)
open MolQuery (PointMap Rows)

open scoped InnerProductSpace

private theorem swap_ray (g : Geometry) (x y : V) :
    SameRay (-x) (adjust g y) ↔ SameRay x (adjust (opposite g) y) := by
  cases g
  · simpa [adjust,opposite] using ray_neg x (-y)
  exact ray_neg x y

private theorem good_four {a l s r t : V} (orth : ⟪a,l⟫_ℝ = 0)
    (ne : l ≠ 0 → a ≠ 0) :
    Good a (![l,s,r,t] : Fin 4 → V) 1 ↔ SameRay l r ∧ SameRay l t ∧ SameRay s r := by
  constructor
  · intro h
    exact ⟨h.ray 0 2,h.ray 0 3,h.ray 1 2⟩
  rintro ⟨h,k,f⟩
  apply good_from_ray (r := (![l,s,r,t] : Fin 4 → V)) 0 (ne h.1) orth
  intro i
  fin_cases i
  · exact h.trans h.symm
  · exact h.trans f.symm
  · exact h
  exact k

theorem planar_normals (g : Geometry) (a l s r t : V) :
    Good a (normals g a l s r t) 1 ↔ Four g a l s r t := by
  rw [← three_iff,alkene_ray,alkene_ray,alkene_ray,← swap_ray g (cp a s) (cp a r)]
  unfold normals
  apply good_four (transverse a l)
  intro h e
  apply h
  rw [e]
  ext i
  fin_cases i <;> simp [cp]

theorem planar_possible (g : Geometry) (a l r : V) (u v : Option V) :
    Possible 1 g a l r u v ↔ Complete g a l r u v := by
  simp only [Possible,Complete,planar_normals]

assert_kernel_only planar_normals
assert_kernel_only planar_possible

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
