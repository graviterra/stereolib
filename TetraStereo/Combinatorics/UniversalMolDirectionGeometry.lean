import TetraStereo.Combinatorics.UniversalTwistPlanarSite

/-!
# Carrier changes at a planar double bond

Use one directed axis at both ends. All four readings amount to one
reference reading and an opposite pair of transverse rays at each end.
The two local conditions are independent of the choice of reference.
Both exclude vanishing normals. The order of the carriers is supplied.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open HexagonStrip Universal Universal.Twist
open scoped InnerProductSpace

def Four (g : Geometry) (a l₀ l₁ r₀ r₁ : V) : Prop :=
  Alkene g a l₀ r₀ ∧ Alkene (opposite g) a l₀ r₁ ∧
  Alkene (opposite g) a l₁ r₀ ∧ Alkene g a l₁ r₁

theorem alkene_symm (g : Geometry) (a l r : V) :
    Alkene g a l r ↔ Alkene g a r l := by
  have h : det a l r = -det a r l := by unfold det; ring
  rw [alkene_iff,alkene_iff,h,neg_eq_zero,real_inner_comm (cp a l)]

private theorem neg_axis (a x : V) : cp (-a) x = -cp a x := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

theorem alkene_reverse (g : Geometry) (a l r : V) :
    Alkene g (-a) r l ↔ Alkene g a l r := by
  have h (x : V) : adjust g (-x) = -adjust g x := by cases g <;> rfl
  rw [alkene_symm g a l r,alkene_ray,alkene_ray,neg_axis,neg_axis,h,ray_neg]

theorem alkene_unique {g h : Geometry} {a l r : V}
    (x : Alkene g a l r) (y : Alkene h a l r) : g = h := by
  have p := ((alkene_iff ..).mp x).2
  have q := ((alkene_iff ..).mp y).2
  cases g <;> cases h
  · rfl
  · exact False.elim (lt_asymm p q)
  · exact False.elim (lt_asymm q p)
  · rfl

/-- For an established reading, the alternate reading on the right
is equivalent to the two right normals pointing in opposite directions. -/
theorem change_right {g : Geometry} {a l r : V} (x : Alkene g a l r) (s : V) :
    Alkene (opposite g) a l s ↔ Alkene .E a r s := by
  rw [alkene_ray] at x
  rw [alkene_ray,alkene_ray]
  have k : SameRay (adjust g (cp a r)) (adjust (opposite g) (cp a s)) ↔
      SameRay (cp a r) (adjust .E (cp a s)) := by
    cases g
    · rfl
    simpa [adjust,opposite] using ray_neg (cp a r) (-cp a s)
  exact ⟨fun y => k.mp (x.symm.trans y),fun y => x.trans (k.mpr y)⟩

theorem change_left {g : Geometry} {a l r : V} (x : Alkene g a l r) (s : V) :
    Alkene (opposite g) a s r ↔ Alkene .E a l s := by
  rw [alkene_symm (opposite g)]
  exact change_right ((alkene_symm ..).mp x) s

theorem four_iff (g : Geometry) (a l₀ l₁ r₀ r₁ : V) :
    Four g a l₀ l₁ r₀ r₁ ↔
      Alkene g a l₀ r₀ ∧ Alkene .E a l₀ l₁ ∧ Alkene .E a r₀ r₁ := by
  constructor
  · rintro ⟨x,y,z,_⟩
    exact ⟨x,(change_left x l₁).mp z,(change_right x r₁).mp y⟩
  rintro ⟨x,u,v⟩
  have z := (change_left x l₁).mpr u
  have w := (change_right z r₁).mpr v
  have t : opposite (opposite g) = g := by cases g <;> rfl
  rw [t] at w
  exact ⟨x,(change_right x r₁).mpr v,z,w⟩

theorem four_reverse (g : Geometry) (a l₀ l₁ r₀ r₁ : V) :
    Four g (-a) r₀ r₁ l₀ l₁ ↔ Four g a l₀ l₁ r₀ r₁ := by
  simp only [Four,alkene_reverse]
  exact and_congr_right fun _ => and_left_comm

theorem four_unique {g h : Geometry} {a l₀ l₁ r₀ r₁ : V}
    (x : Four g a l₀ l₁ r₀ r₁) (y : Four h a l₀ l₁ r₀ r₁) : g = h :=
  alkene_unique x.1 y.1

theorem planar_local {I : Type} (s : Site I) (p : I → V) (g : Geometry) :
    Good (p s.b-p s.a) (s.normals g p) 1 ↔
      Alkene g (p s.b-p s.a) (p s.l₀-p s.a) (p s.r₀-p s.b) ∧
      Alkene .E (p s.b-p s.a) (p s.l₀-p s.a) (p s.l₁-p s.a) ∧
      Alkene .E (p s.b-p s.a) (p s.r₀-p s.b) (p s.r₁-p s.b) :=
  (planar_site s p g).trans (four_iff ..)

assert_kernel_only alkene_symm
assert_kernel_only alkene_reverse
assert_kernel_only alkene_unique
assert_kernel_only change_right
assert_kernel_only change_left
assert_kernel_only four_iff
assert_kernel_only four_reverse
assert_kernel_only four_unique
assert_kernel_only planar_local
end TetraStereo.Combinatorics.UniversalStereo.MolDirection
