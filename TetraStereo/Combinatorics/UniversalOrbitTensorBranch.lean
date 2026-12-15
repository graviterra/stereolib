import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonStrip
import TetraStereo.Combinatorics.UniversalOrbitTensorSpatial

/-!
# A contractible spatial branch with uniform clearance and fixed hand

These are actual normalized poses with fixed lab coordinates for O, P
and Q. No quotient by relabelling is taken when recovering the slopes.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Hinge UniversalStereo Mirror
noncomputable section

def branch (J : Set ℝ) := frame '' strip J

def recover (p : Axes) : ℝ × ℝ :=
  (p (3,2)/(1+p (3,0)),p (2,2)/(1+p (2,1)))

theorem recover_frame (r : ℝ × ℝ) : recover (frame r) = r :=
  Prod.ext (half_arm r.1) (half_arm r.2)

variable {J : Set ℝ}

theorem safe_denominators {p : Axes} (hp : p ∈ branch J) :
    1+p (3,0) ≠ 0 ∧ 1+p (2,1) ≠ 0 := by
  obtain ⟨r,_,rfl⟩ := hp
  have ok (u : ℝ) : 1+(arm u).1 ≠ 0 := by
    have eq : 1+(arm u).1 = 2/(1+u^2) := by simp [arm]; field_simp; ring
    rw [eq]
    positivity
  exact ⟨ok r.1,ok r.2⟩

def frameChart (J : Set ℝ) : ↥(strip J) ≃ₜ ↥(branch J) where
  toFun r := ⟨_,r.val,r.property,rfl⟩
  invFun p := ⟨recover p.val,by
    obtain ⟨_,r,m,rfl⟩ := p
    simpa only [recover_frame] using m⟩
  left_inv r := Subtype.ext (recover_frame r.val)
  right_inv p := by
    apply Subtype.ext
    change frame (recover p.val) = p.val
    obtain ⟨_,r,_,rfl⟩ := p
    exact congrArg frame (recover_frame r)
  continuous_toFun := (frame_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    have c (i : UniversalStereo.Coord (Fin 5)) : Continuous (fun p : branch J => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact Continuous.prodMk
      ((c (3,2)).div (continuous_const.add (c (3,0))) (fun p => (safe_denominators p.property).1))
      ((c (2,2)).div (continuous_const.add (c (2,1))) (fun p => (safe_denominators p.property).2))

theorem branch_contractible (sub : J ⊆ Ico (1:ℝ) 2) (cv : Convex ℝ J)
    (ne : J.Nonempty) : ContractibleSpace ↥(branch J) :=
  (frameChart J).contractibleSpace_iff.mp (strip_contractible sub cv ne)

theorem branch_spec (sub : J ⊆ Ico (1:ℝ) 2) {p : Axes} (hp : p ∈ branch J) :
    (∃ k ∈ J, Spatial k (decode p)) ∧ hand p < 0 ∧ Chiral paired p := by
  obtain ⟨r,⟨hu,hv,hk⟩,rfl⟩ := hp
  refine ⟨⟨_,hk,?_⟩,negative_hand hu.1 hv.2,negative_chiral hu.1 hv.2⟩
  rw [frame,place,decode_encode]
  exact placement_spatial (sub hk)

theorem branch_iff (i : Input) (v : ℝ) :
    frame (i.val,v) ∈ branch J ↔ v ∈ Ioo (-1:ℝ) 0 ∧ sep i.val v ∈ J := by
  constructor
  · rintro ⟨r,m,e⟩
    have g := congrArg recover e
    rw [recover_frame,recover_frame] at g
    subst r
    exact m.2
  exact fun h => ⟨_,⟨i.property,h⟩,rfl⟩

assert_kernel_only recover_frame
assert_kernel_only safe_denominators
assert_kernel_only frameChart
assert_kernel_only branch_contractible
assert_kernel_only branch_spec
assert_kernel_only branch_iff
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
