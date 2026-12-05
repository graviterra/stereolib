import Rule1bStagedReport

namespace Rule1bStagedIsotopes
open TetraStereo.Examples.BlueBookRingDuplicate (isotopeControl)
open Rule1bStagedTree (view)
open Rule1bStagedReport (addresses addresses_checked)
open private cons_checked correct finish from Rule1bStagedReport
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

private theorem isotope_rows : addresses.all (correct isotopeControl) = true := by
  unfold addresses
  repeat' (apply cons_checked; · decide +kernel)
  rfl

theorem isotope_verified : Rule1bFocusRegions.verifies isotopeControl view = true :=
  finish isotopeControl addresses_checked isotope_rows

end Rule1bStagedIsotopes
assert_kernel_only Rule1bStagedIsotopes.isotope_verified
