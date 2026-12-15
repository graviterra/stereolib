import TetraStereo.Combinatorics.HexagonOrbitFrame
import TetraStereo.KernelOnly

/-!
# Two trivalent junctions sharing two neighbors

At each junction the three outward arms form an orthonormal frame.
Compare the third arms of the frames. The handedness controls a
genuine branch, so a special coordinate realization alone would
not justify exclusion of an exceptional length.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open HexagonStrip HexagonOrbit
open scoped InnerProductSpace

structure Frame (x y z : V) : Prop where
  xx : ⟪x,x⟫_ℝ = 1
  yy : ⟪y,y⟫_ℝ = 1
  zz : ⟪z,z⟫_ℝ = 1
  xy : ⟪x,y⟫_ℝ = 0
  xz : ⟪x,z⟫_ℝ = 0
  yz : ⟪y,z⟫_ℝ = 0

variable {x y z t v : V}

theorem Frame.dual (f : Frame x y z) (w : V) :
    det x y z * det x y w = ⟪z,w⟫_ℝ := by
  rw [mixed_gram,real_inner_comm x y,real_inner_comm x z,real_inner_comm y z]
  simp only [f.xx,f.yy,f.xy,f.xz,f.yz,one_mul,zero_mul,mul_zero,sub_zero,add_zero]

theorem Frame.sign (f : Frame x y z) : det x y z = 1 ∨ det x y z = -1 := by
  have h := f.dual z
  rw [f.zz] at h
  rw [← sub_eq_zero,← sub_eq_zero (a:=det x y z) (b:=-1),← mul_eq_zero]
  linarith

theorem translate_det (x y t : V) : det (x-t) (y-t) t = det x y t := by
  simp [det]
  ring

theorem projections (f : Frame x y z) (g : Frame (x-t) (y-t) v) :
    ⟪y,t⟫_ℝ = ⟪x,t⟫_ℝ ∧ ⟪t,t⟫_ℝ = 2*⟪x,t⟫_ℝ := by
  have a := g.xx
  have b := g.yy
  simp only [inner_sub_left,inner_sub_right,real_inner_comm x t,real_inner_comm y t,
    f.xx,f.yy] at a b
  constructor <;> linarith

theorem Frame.offset (f : Frame x y z) (g : Frame (x-t) (y-t) v) :
    ⟪z,t⟫_ℝ^2 = 2*⟪x,t⟫_ℝ*(1-⟪x,t⟫_ℝ) := by
  obtain ⟨a,b⟩ := projections f g
  have e := f.dual z
  rw [f.zz] at e
  rw [← f.dual t,mul_pow,sq (det x y z),e,sq,mixed_gram x y t,
    real_inner_comm x t,real_inner_comm y t,real_inner_comm x y,
    f.xx,f.yy,f.xy,a,b]
  ring

theorem arms (f : Frame x y z) (g : Frame (x-t) (y-t) v) :
    (det x y z * det (x-t) (y-t) v) * ⟪v,z⟫_ℝ = 1-2*⟪x,t⟫_ℝ := by
  obtain ⟨a,_⟩ := projections f g
  have e := g.dual v
  rw [g.zz] at e
  rw [← g.dual z,show ∀ d u w : ℝ, d*u*(u*w) = u*u*(d*w) by intros; ring,e,one_mul,
    mixed_gram]
  simp only [inner_sub_right,real_inner_comm x y,real_inner_comm x z,real_inner_comm y z,
    f.xx,f.yy,f.zz,f.xy,f.xz,f.yz,a]
  ring

theorem distance (f : Frame x y z) (g : Frame (x-t) (y-t) v) :
    ‖z-(t+v)‖^2 = 2 + 2*⟪x,t⟫_ℝ - 2*⟪z,t⟫_ℝ + 2*⟪v,t⟫_ℝ - 2*⟪v,z⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_comm z v,
    real_inner_comm t v,real_inner_comm t z,f.zz,g.zz,(projections f g).2]
  ring

theorem alternatives (f : Frame x y z) (g : Frame (x-t) (y-t) v) :
    let w := 1 - ⟪x,t⟫_ℝ
    let d := ‖z-(t+v)‖^2
    d = 6*(1-w) ∨ (d-2-2*w)^2 = 32*w*(1-w) := by
  have h := g.dual t
  rw [translate_det] at h
  have a := arms f g
  have c := distance f g
  have e := f.dual t
  have off := f.offset g
  dsimp
  rcases f.sign with p|p <;> rcases g.sign with q|q <;> rw [p,q] at a <;>
    rw [p] at e <;> rw [q] at h
  · left; linarith
  · right
    rw [show ‖z-(t+v)‖^2 - 2 - 2*(1-⟪x,t⟫_ℝ) = -4*⟪z,t⟫_ℝ by linarith,
      mul_pow,off]
    ring
  · right
    rw [show ‖z-(t+v)‖^2 - 2 - 2*(1-⟪x,t⟫_ℝ) = -4*⟪z,t⟫_ℝ by linarith,
      mul_pow,off]
    ring
  left; linarith

theorem excluded (f : Frame x y z) (g : Frame (x-t) (y-t) v)
    (lo : 0 < 1 - ⟪x,t⟫_ℝ) (hi : 1 - ⟪x,t⟫_ℝ ≤ 1/2) :
    ‖z-(t+v)‖^2 ≠ 2 := by
  intro h
  rcases alternatives f g with p|p
  · linarith
  rw [h] at p
  nlinarith [mul_pos lo (show 0 < 8-9*(1-⟪x,t⟫_ℝ) by linarith)]

assert_kernel_only Frame.sign
assert_kernel_only Frame.offset
assert_kernel_only arms
assert_kernel_only alternatives
assert_kernel_only excluded
end TetraStereo.Combinatorics.Universal.Guard.Bridge
