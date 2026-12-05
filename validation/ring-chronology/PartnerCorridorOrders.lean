import PartnerPhysicalFork

/-! Two effects of methylene spacers on a sorted Rule 1a comparison. -/
namespace PartnerCorridorOrders
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerPhysicalFork PartnerSortedContexts PartnerCopyCorridor
open private stack from TetraStereo.Engine.RingRationalLigand
open private children source from TetraStereo.Engine.RingAlkeneAuxiliary
open private Label from PartnerCopyCorridor

def extend : Nat → Table → Table
  | 0,tail => tail
  | k+1,tail => stack 6 [extend k tail,[[([],1)]],[[([],1)]]]

private theorem leaf {m t} (h : Label m t 1) (ends : children t = []) : Realizes m t [[([],1)]] := by
  change Realizes m t (stack 1 [])
  apply assemble _ (ends ▸ List.Perm.nil) .nil
  simp [h,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]

theorem physical {m k t tip rows} (chain : Corridor m k t tip) (key : Realizes m tip rows) :
    Realizes m t (extend k rows) := by
  induction chain with
  | atFork => exact key
  | spacer carbon perm _ h he j je ih =>
    apply assemble _ perm (.cons (ih key) (.cons (leaf h he) (.cons (leaf j je) .nil)))
    simp [carbon,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]

/-- A side arm with k methylenes hides every difference beyond those k
carbons for the first k spheres, regardless of its continuation. -/
theorem common_prefix (k : Nat) (a b : Table) : (extend k a).take k = (extend k b).take k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [extend,stack_take,List.map_cons,ih]

/-- An already signed first difference moves out by exactly k spheres in
the complete comparison of the two physical corridors. -/
theorem transfer {z d a b} (key : FirstGreater z d a b) (k : Nat) :
    FirstGreater z (d+k) (extend k a) (extend k b) := by
  induction k with
  | zero => exact key
  | succ k ih => exact ih.parent 6 (List.Perm.refl _)

end PartnerCorridorOrders
assert_kernel_only PartnerCorridorOrders.physical
assert_kernel_only PartnerCorridorOrders.common_prefix
assert_kernel_only PartnerCorridorOrders.transfer
