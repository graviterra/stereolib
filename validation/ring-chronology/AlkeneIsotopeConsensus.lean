import AlkeneRefinementReplay

namespace AlkeneRefinementReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneRefinement RingAlkeneUniformOrder
open private isotopeRing geom from AlkeneRefinementReplay
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

/-- Each bit selects which of two symmetry-related positions bears its isotope. -/
def labelledRing (carbonSide hydrogenSide : Bool) :=
  isotopeRing (some (if carbonSide then 3 else 5)) (some (if hydrogenSide then 7 else 8))

private theorem agreement (c h : Bool) :
    fromRaw? (labelledRing c h) (geom (labelledRing c h)) 0 1 =
      some (if c = h then .Z else .E) := by
  cases c <;> cases h <;> decide +kernel

/-- Moving either label alone reverses the descriptor. Moving both preserves it,
for each modeled digraph layout and every mixed real/duplicate policy. -/
theorem isotope_assignment (c h : Bool) (l : Layout) (p : RingMixedPrecedence.Policy) (fallback : Later) :
    let m := labelledRing c h
    (frame m (geom m) 0 1).bind (l.read (pair (completion p fallback)) m) =
      some (if c = h then .Z else .E) :=
  consensus_all (agreement c h) l p fallback

end AlkeneRefinementReplay
assert_kernel_only AlkeneRefinementReplay.isotope_assignment
