import TetraStereo.OneCenter.AuthoritativeLocalizedTetrahedralDescriptor
import TetraStereo.KernelOnly

/-! Four-ligand and centre-based volume readings for strained ring geometries. -/
set_option autoImplicit false

namespace TetraStereo.OneCenter.CartesianPoint3
open CertifiedLocalizedCIPInput (descriptorOfOrientedVolume?)

/-- Position with barycentric weights u, v, w, 1-u-v-w in a ligand tetrahedron. -/
def barycentricPoint (a b c d : CartesianPoint3) (u v w : ℚ) : CartesianPoint3 :=
  let coord (x y z t : ℚ) := t + u*(x-t) + v*(y-t) + w*(z-t)
  ⟨coord a.x b.x c.x d.x, coord a.y b.y c.y d.y, coord a.z b.z c.z d.z⟩

/-- Replacing ligand four by the central atom scales the determinant by the
central atom's barycentric weight on that ligand. A negative weight reverses
the sign. This identity also applies on a face or a degenerate tetrahedron. -/
theorem orientedVolume_at_center (a b c d : CartesianPoint3) (u v w : ℚ) :
    orientedVolume a b c (barycentricPoint a b c d u v w) =
      (1-u-v-w) * orientedVolume a b c d := by
  simp only [orientedVolume,barycentricPoint]
  ring

/-- A positive fourth barycentric weight suffices for the two descriptor
readings to agree. Interior points satisfy this for every choice of ligand four. -/
theorem same_hand_at_center (a b c d : CartesianPoint3) (u v w : ℚ)
    (interior : 0 < 1-u-v-w) :
    descriptorOfOrientedVolume? (orientedVolume a b c (barycentricPoint a b c d u v w)) =
      descriptorOfOrientedVolume? (orientedVolume a b c d) := by
  rw [orientedVolume_at_center]
  rcases lt_trichotomy (orientedVolume a b c d) 0 with neg | zero | pos
  · simp [descriptorOfOrientedVolume?,neg,mul_neg_of_pos_of_neg interior neg]
  · simp [descriptorOfOrientedVolume?,zero]
  · have scaled := mul_pos interior pos
    simp [descriptorOfOrientedVolume?,pos,scaled,not_lt.mpr pos.le,not_lt.mpr scaled.le]

end TetraStereo.OneCenter.CartesianPoint3

assert_kernel_only TetraStereo.OneCenter.CartesianPoint3.orientedVolume_at_center
assert_kernel_only TetraStereo.OneCenter.CartesianPoint3.same_hand_at_center
