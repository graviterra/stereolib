import TetraStereo.Combinatorics.UniversalEnergyChecked
import TetraStereo.Combinatorics.UniversalEnergyHinge

/-!
# Computational checks for the motion decision

Specializing to the four-cycle permits a single rational comparison.
The comparison is proved equal to the general metered verdict for
every rational threshold. The guards run the specialization and
the general solver is checked through the equality theorem.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Replay
open Hinge

def hinge (a : ℚ) := decide (4 ≤ a)

theorem hinge_eq (a : ℚ) :
    (checkPathM hard strain a vars full start finish).out = some (hinge a) := by
  rw [checkPathM_some _ _ _ _ _ _ _ (compact a),barrier,hinge,decide_eq_true_eq]
  norm_cast

theorem hinge_spatial (a : ℚ) :
    hinge a = true ↔ JoinedIn (space a) (D (realPoint start)) (D (realPoint finish)) := by
  rw [spatial_barrier,hinge,decide_eq_true_eq]
  norm_cast

#guard ([-1,0,3999/1000,4,4001/1000,100] : List ℚ).map hinge ==
  [false,false,false,true,true,true]


assert_kernel_only hinge_eq
assert_kernel_only hinge_spatial
end TetraStereo.Combinatorics.Universal.Energy.Replay
