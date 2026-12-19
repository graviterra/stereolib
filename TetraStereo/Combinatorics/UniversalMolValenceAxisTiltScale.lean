import TetraStereo.Combinatorics.UniversalMolValenceAxisTiltGeometry

/-! # Positive scales for vacant second arms -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal (Expr Formula)
open MolQuery (PointMap Rows)

theorem left_scale {a l s : V} {u : Option V} (h : Side a l u s) :
    ∃ x : ℝ, 0 < x ∧ -cp a s = x • (-cp a (u.getD (-l))) := by
  cases u with
  | some w => exact ⟨1,one_pos,by rw [show s = w from h,one_smul]; rfl⟩
  | none =>
    obtain ⟨x,y,hx,_,rfl⟩ := h
    refine ⟨x,hx,?_⟩
    ext i
    fin_cases i <;> simp [cp] <;> ring

theorem right_scale (g : Geometry) {a r t : V} {v : Option V} (h : Side (-a) r v t) :
    ∃ x : ℝ, 0 < x ∧ adjust (opposite g) (cp a t) =
      x • adjust (opposite g) (cp a (v.getD (-r))) := by
  cases v with
  | some w => exact ⟨1,one_pos,by rw [show t = w from h,one_smul]; rfl⟩
  | none =>
    obtain ⟨x,y,hx,_,rfl⟩ := h
    refine ⟨x,hx,?_⟩
    ext i
    cases g <;> fin_cases i <;> simp [adjust,opposite,cp] <;> ring

assert_kernel_only left_scale
assert_kernel_only right_scale

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
