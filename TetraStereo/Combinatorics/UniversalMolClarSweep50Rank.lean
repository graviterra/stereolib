import TetraStereo.Combinatorics.UniversalMolClarSweep50AA
import TetraStereo.Combinatorics.UniversalMolClarSweep50AB
import TetraStereo.Combinatorics.UniversalMolClarSweep50AC
import TetraStereo.Combinatorics.UniversalMolClarSweep50AD
import TetraStereo.Combinatorics.UniversalMolClarSweep50AE
import TetraStereo.Combinatorics.UniversalMolClarSweep50BB
import TetraStereo.Combinatorics.UniversalMolClarSweep50BC
import TetraStereo.Combinatorics.UniversalMolClarSweep50BD
import TetraStereo.Combinatorics.UniversalMolClarSweep50BE
import TetraStereo.Combinatorics.UniversalMolClarSweep50CC
import TetraStereo.Combinatorics.UniversalMolClarSweep50CD
import TetraStereo.Combinatorics.UniversalMolClarSweep50CE
import TetraStereo.Combinatorics.UniversalMolClarSweep50DD
import TetraStereo.Combinatorics.UniversalMolClarSweep50DE
import TetraStereo.Combinatorics.UniversalMolClarSweep50EE

/-! # A triangular submatrix of order 90,047 on the 50-site patch -/
namespace TetraStereo.Clar.Patch50
open Packed
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000

theorem stair : Stair G.edge 90047 (outcome chartRows) :=
  (cover0_0
      |>.join cover0_1
      |>.join cover0_2
      |>.join cover0_3
      |>.join cover0_4
      |>.join cover1_1
      |>.join cover1_2
      |>.join cover1_3
      |>.join cover1_4
      |>.join cover2_2
      |>.join cover2_3
      |>.join cover2_4
      |>.join cover3_3
      |>.join cover3_4
      |>.join cover4_4).done (by decide +kernel)

assert_kernel_only stair
end TetraStereo.Clar.Patch50
