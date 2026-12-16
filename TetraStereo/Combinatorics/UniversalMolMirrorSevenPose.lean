import TetraStereo.Combinatorics.UniversalMolMirrorTheta
import TetraStereo.Combinatorics.UniversalMolMirrorCenteredFrame

/-!
# A reflected point set on a connected seven-sheet graph

All 35 sites are distinct. The 21 internal sites lie in the plane
of reflection. Each one is equidistant from its two actual neighbours.
The coordinates describe a linkage, without energy or valence claims.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip MolIdeal

def mark : Role → Option Gate
  | .via g => some g
  | _ => none

def offset : Gate → ℕ
  | .plain => 1
  | .spin => 8
  | .flip => 15

noncomputable def pose : Vertex → V
  | (.left,i) => !₂[2*(i.val:ℝ),0,-7]
  | (.right,i) => !₂[2*(i.val:ℝ),0,7]
  | (.via g,i) => !₂[(i.val:ℝ) + ((route false g i).val:ℝ) +
      (if g = .plain then 1 else 0), (i.val:ℝ) + offset g,0]

theorem offset_unique : ∀ g h : Gate, ∀ i j : Sheet, i.val + offset g = j.val + offset h →
    g = h ∧ i = j := by
  decide +kernel

theorem offset_pos : ∀ g : Gate, 0 < offset g := by decide +kernel

assert_kernel_only offset_unique
assert_kernel_only offset_pos
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

