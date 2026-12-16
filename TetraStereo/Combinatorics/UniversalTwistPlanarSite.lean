import TetraStereo.Combinatorics.UniversalTwistPlanar

/-! # Three exact planar readings determine the fourth -/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip UniversalStereo

variable {I : Type}

private theorem rev (a x y : V) : cp a (x-y) = -cp a (y-x) := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

private theorem normal_one (s : Site I) (p : I → V) (g : Geometry) :
    s.normals g p 1 = -cp (p s.b-p s.a) (p s.l₁-p s.a) :=
  rev _ (p s.a) (p s.l₁)

private theorem normal_two (s : Site I) (p : I → V) (g : Geometry) :
    s.normals g p 2 = adjust g (cp (p s.b-p s.a) (p s.r₀-p s.b)) := by
  cases g
  · rfl
  exact rev _ (p s.b) (p s.r₀)

private theorem normal_three (s : Site I) (p : I → V) (g : Geometry) :
    s.normals g p 3 = adjust (opposite g) (cp (p s.b-p s.a) (p s.r₁-p s.b)) := by
  cases g
  · exact rev _ (p s.b) (p s.r₁)
  rfl

private theorem ray_flip (g : Geometry) (x y : V) :
    SameRay (-x) (adjust g y) ↔ SameRay x (adjust (opposite g) y) := by
  cases g
  · simpa [adjust,opposite] using ray_neg x (-y)
  exact ray_neg x y

theorem planar_three (s : Site I) (p : I → V) (g : Geometry) :
    Good (p s.b-p s.a) (s.normals g p) 1 ↔
      Alkene g (p s.b-p s.a) (p s.l₀-p s.a) (p s.r₀-p s.b) ∧
      Alkene (opposite g) (p s.b-p s.a) (p s.l₀-p s.a) (p s.r₁-p s.b) ∧
      Alkene (opposite g) (p s.b-p s.a) (p s.l₁-p s.a) (p s.r₀-p s.b) := by
  have aux : Good (p s.b-p s.a) (s.normals g p) 1 ↔
      SameRay (s.normals g p 0) (s.normals g p 2) ∧
      SameRay (s.normals g p 0) (s.normals g p 3) ∧
      SameRay (s.normals g p 1) (s.normals g p 2) := by
    refine ⟨fun h => ⟨h.ray 0 2,h.ray 0 3,h.ray 1 2⟩,?_⟩
    rintro ⟨h,k,t⟩
    have ne : p s.b-p s.a ≠ 0 := by
      intro e
      apply h.1
      rw [Site.normals,e]
      ext i
      fin_cases i <;> simp [cp]
    apply good_from_ray (r := s.normals g p) 0 ne (transverse _ (p s.l₀-p s.a))
    intro i
    fin_cases i
    · exact h.trans h.symm
    · exact h.trans t.symm
    · exact h
    exact k
  rw [aux,normal_one,normal_two,normal_three,ray_flip,alkene_ray,alkene_ray,alkene_ray]
  rfl

theorem planar_site (s : Site I) (p : I → V) (g : Geometry) :
    Good (p s.b-p s.a) (s.normals g p) 1 ↔
      Alkene g (p s.b-p s.a) (p s.l₀-p s.a) (p s.r₀-p s.b) ∧
      Alkene (opposite g) (p s.b-p s.a) (p s.l₀-p s.a) (p s.r₁-p s.b) ∧
      Alkene (opposite g) (p s.b-p s.a) (p s.l₁-p s.a) (p s.r₀-p s.b) ∧
      Alkene g (p s.b-p s.a) (p s.l₁-p s.a) (p s.r₁-p s.b) := by
  constructor
  · intro h
    obtain ⟨x,y,z⟩ := (planar_three s p g).mp h
    refine ⟨x,y,z,(alkene_ray ..).mpr ?_⟩
    have k := h.ray 1 3
    rw [normal_one,normal_three,ray_flip] at k
    cases g <;> exact k
  rintro ⟨x,y,z,_⟩
  exact (planar_three s p g).mpr ⟨x,y,z⟩

assert_kernel_only planar_three
assert_kernel_only planar_site
end TetraStereo.Combinatorics.Universal.Twist
