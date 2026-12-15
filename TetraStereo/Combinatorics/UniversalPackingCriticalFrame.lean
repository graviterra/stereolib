import TetraStereo.Combinatorics.UniversalPackingCriticalPlane

/-!
# Recovering width from a spatial frame

Use the central span d as an axis. The site touched on the left has
offset r from the left center. Offsets u and v are measured from the
right center. The bridge offset z is measured from the left center.
The vector n joins the two left outer sites.
-/
namespace TetraStereo.Combinatorics.Universal.Packing.Critical
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Frame (w t : ℝ) (d r u v z n : V) : Prop where
  dd : ⟪d,d⟫_ℝ = spanSq w
  rr : ⟪r,r⟫_ℝ = 1
  uu : ⟪u,u⟫_ℝ = t
  vv : ⟪v,v⟫_ℝ = 1
  zz : ⟪z,z⟫_ℝ = 1
  dr : ⟪d,r⟫_ℝ = (1+w)/2
  du : ⟪d,u⟫_ℝ = -(t+w)/2
  dv : ⟪d,v⟫_ℝ = -(1+w)/2
  dz : ⟪d,z⟫_ℝ = spanSq w/2
  ru : ⟪r,u⟫_ℝ = -w
  rv : ⟪r,v⟫_ℝ = -w
  rz : ⟪r,z⟫_ℝ = 1/2
  uz : ⟪u,z⟫_ℝ = -w/2
  ne : n ≠ 0
  nd : ⟪n,d⟫_ℝ = 0
  nu : ⟪n,u⟫_ℝ = 0
  nv : ⟪n,v⟫_ℝ = 0

variable {w t : ℝ} {d r u v z n : V}

theorem Frame.axis (f : Frame w t d r u v z n) (hw : 0 ≤ w) : d ≠ 0 := by
  intro e
  have h := f.dd
  rw [e,inner_zero_left] at h
  exact (span_pos hw).ne h

theorem Frame.bridge (f : Frame w t d r u v z n) (hw : 0 ≤ w) :
    bridgeDet w t = 0 := by
  have hd := f.axis hw
  have hh := span_pos hw
  have e := planar hd (transverse_ortho hd r) (transverse_ortho hd u) (transverse_ortho hd z)
  simp only [transverse_dot hd,f.dd,f.rr,f.uu,f.zz,f.dr,f.du,f.dz,f.ru,f.rz,f.uz] at e
  unfold bridgeDet residual radiusSq coupling touch
  refine Eq.trans ?_ e
  congr 1 <;> field_simp <;> ring

theorem Frame.side (f : Frame w t d r u v z n) (hw : 0 ≤ w) : sideEq w t = 0 := by
  have hd := f.axis hw
  have e := transverse_side hd f.ne f.nd (transverse_preserve f.nd f.nu)
    (transverse_preserve f.nd f.nv) (transverse_ortho hd r)
    (transverse_ortho hd u) (transverse_ortho hd v)
  simp only [transverse_dot hd,f.dd,f.vv,f.uu,f.dr,f.du,f.dv,f.ru,f.rv] at e
  unfold sideEq residual coupling
  refine Eq.trans ?_ e
  ring

theorem Frame.recover (f : Frame w t d r u v z n) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (ht : w^2 < t) : t = 92/27 ∧ w = width :=
  (solve hw ht).mp ⟨f.bridge hw.1,f.side hw.1⟩

assert_kernel_only Frame.axis
assert_kernel_only Frame.bridge
assert_kernel_only Frame.side
assert_kernel_only Frame.recover
end
end TetraStereo.Combinatorics.Universal.Packing.Critical
