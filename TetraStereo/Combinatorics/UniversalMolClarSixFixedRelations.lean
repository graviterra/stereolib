import TetraStereo.Combinatorics.UniversalMolClarSixTrades

/-! # Three further relations at the designated X pair

For two Z spectators only equality of their component labels
matters. These identities hold for every unordered pair and
also for the redundant ordered or repeated choices.
-/
namespace TetraStereo.Clar.Patch50.FixedPair
open Six Packed
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def component (a : Side) := part bothX (row 24 5 a.p) a.f

def together (a : Side) (x y : Sites Idx) : ℤ :=
  if component a x = component a y then 1 else 0

def diff (j : Fin 39) (x y : Sites Idx) :=
  together (witnesses j).left x y - together (witnesses j).right x y

theorem counts :
    (witnesses 9).count = 6 ∧ (witnesses 10).count = 4 ∧
    (witnesses 32).count = 6 ∧ (witnesses 33).count = 4 ∧
    (witnesses 7).count = 6 ∧ (witnesses 8).count = 4 ∧
    (witnesses 20).count = 6 ∧ (witnesses 21).count = 4 ∧
    (witnesses 16).count = 4 ∧ (witnesses 17).count = 4 ∧
    (witnesses 18).count = 6 ∧ (witnesses 22).count = 6 ∧
    (witnesses 24).count = 8 := by decide +kernel

theorem relations : ∀ x y,
    diff 10 x y + diff 32 x y = diff 9 x y + diff 33 x y ∧
    diff 8 x y + diff 20 x y = diff 7 x y + diff 21 x y ∧
    diff 16 x y + diff 18 x y + diff 22 x y = diff 17 x y + diff 24 x y := by
  decide +kernel

assert_kernel_only counts
assert_kernel_only relations
end
end TetraStereo.Clar.Patch50.FixedPair
