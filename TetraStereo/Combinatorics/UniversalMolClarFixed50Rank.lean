import TetraStereo.Combinatorics.UniversalMolClarFixed50AA
import TetraStereo.Combinatorics.UniversalMolClarFixed50AB
import TetraStereo.Combinatorics.UniversalMolClarFixed50AC
import TetraStereo.Combinatorics.UniversalMolClarFixed50AD
import TetraStereo.Combinatorics.UniversalMolClarFixed50AE
import TetraStereo.Combinatorics.UniversalMolClarFixed50BB
import TetraStereo.Combinatorics.UniversalMolClarFixed50BC
import TetraStereo.Combinatorics.UniversalMolClarFixed50BD
import TetraStereo.Combinatorics.UniversalMolClarFixed50BE
import TetraStereo.Combinatorics.UniversalMolClarFixed50CC
import TetraStereo.Combinatorics.UniversalMolClarFixed50CD
import TetraStereo.Combinatorics.UniversalMolClarFixed50CE
import TetraStereo.Combinatorics.UniversalMolClarFixed50DD
import TetraStereo.Combinatorics.UniversalMolClarFixed50DE
import TetraStereo.Combinatorics.UniversalMolClarFixed50EE

/-! # A triangular submatrix in a single product basis -/
namespace TetraStereo.Clar.Patch50
open Packed
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000

theorem fixedRank : Triangular G.edge 90086 (mixed positiveRows bothX) :=
  (joint0_0
      |>.join joint0_1
      |>.join joint0_2
      |>.join joint0_3
      |>.join joint0_4
      |>.join joint1_1
      |>.join joint1_2
      |>.join joint1_3
      |>.join joint1_4
      |>.join joint2_2
      |>.join joint2_3
      |>.join joint2_4
      |>.join joint3_3
      |>.join joint3_4
      |>.join joint4_4).done (by decide +kernel)

assert_kernel_only fixedRank
end TetraStereo.Clar.Patch50
