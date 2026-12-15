import TetraStereo.Combinatorics.UniversalFlipBridge

/-!
# The nondegeneracy test for a triangular attachment

The Gram determinant of the two anchored edges is four times the
squared area of the face. The tip does not enter this expression.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open scoped InnerProductSpace

noncomputable def area (p : Pose) : ℝ :=
  ‖p 1 - p 0‖^2 * ‖p 2-p 0‖^2 - ⟪p 1-p 0,p 2-p 0⟫_ℝ^2

end TetraStereo.Combinatorics.Universal.Flip
