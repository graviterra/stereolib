import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.Induction
import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.KernelOnly

/-! # Relative heights on a cycle of shared tethers

The indexed cycle has a first tether and zero or more subsequent tethers.
Each edge reads whether its two endpoints have different binary heights.
The final edge compares the last tether to the first, including the one-site case.
-/

namespace TetraStereo.Combinatorics.SharedTetherParity

/-- Read consecutive height differences along an open path. -/
def pathRead (first : Bool) : List Bool → List Bool
  | [] => []
  | h :: tail => (first ^^ h) :: pathRead h tail

/-- Recover subsequent heights from one starting height and the open-path readings. -/
def liftPath (first : Bool) : List Bool → List Bool
  | [] => []
  | e :: es => (first ^^ e) :: liftPath (first ^^ e) es

def lastHeight (first : Bool) : List Bool → Bool
  | [] => first
  | h :: tail => lastHeight h tail

def parity : List Bool → Bool
  | [] => false
  | e :: es => e ^^ parity es

@[simp] theorem pathRead_lift (first : Bool) (edges : List Bool) :
    pathRead first (liftPath first edges) = edges := by
  induction edges generalizing first with
  | nil => rfl
  | cons e es ih => simp [liftPath, pathRead, ih]

@[simp] theorem lift_pathRead (first : Bool) (heights : List Bool) :
    liftPath first (pathRead first heights) = heights := by
  induction heights generalizing first with
  | nil => rfl
  | cons h hs ih => simp [liftPath, pathRead, ih]

/-- Reversing the starting height reverses every reconstructed height. -/
theorem liftPath_complement (first : Bool) (edges : List Bool) :
    liftPath (!first) edges = (liftPath first edges).map Bool.not := by
  induction edges generalizing first with
  | nil => rfl
  | cons e es ih => simp only [liftPath, List.map_cons, Bool.not_xor, ih]

/-- Relative signs along any open path telescope to the two endpoint heights. -/
theorem path_parity (first : Bool) (heights : List Bool) :
    parity (pathRead first heights) = (first ^^ lastHeight first heights) := by
  induction heights generalizing first with
  | nil => simp [parity, pathRead, lastHeight]
  | cons h hs ih => simp [parity, pathRead, lastHeight, ih]

private theorem parity_append_one (edges : List Bool) (e : Bool) :
    parity (edges ++ [e]) = (parity edges ^^ e) := by
  induction edges with
  | nil => simp [parity]
  | cons a as ih => simp [parity, ih]

/-- Nonempty indexed tether array, recorded as its first height and the remaining heights. -/
abbrev Heights := Bool × List Bool

/-- The open-path readings followed by the reading on the closing edge. -/
def cycleRead (h : Heights) : List Bool :=
  pathRead h.1 h.2 ++ [lastHeight h.1 h.2 ^^ h.1]

theorem cycleRead_length (h : Heights) : (cycleRead h).length = h.2.length + 1 := by
  have length_eq (a : Bool) (tail : List Bool) : (pathRead a tail).length = tail.length := by
    induction tail generalizing a with
    | nil => rfl
    | cons b bs ih => simp [pathRead, ih]
  simp [cycleRead, length_eq]

/-- With the start pinned, all but the closing reading determine the candidate heights. -/
def liftCycle (first : Bool) (edges : List Bool) : Heights :=
  (first, liftPath first edges.dropLast)

theorem lift_cycleRead (h : Heights) : liftCycle h.1 (cycleRead h) = h := by
  simp [liftCycle, cycleRead]

/-- The reconstructed heights pass the closing observation exactly at even parity. -/
theorem cycleRead_lift_iff (first : Bool) {edges : List Bool} (nonempty : edges ≠ []) :
    cycleRead (liftCycle first edges) = edges ↔ parity edges = false := by
  induction edges using List.reverseRecOn with
  | nil => contradiction
  | append_singleton es e _ =>
    have closing : (lastHeight first (liftPath first es) ^^ first) = parity es := by
      rw [Bool.xor_comm]
      simpa only [pathRead_lift] using (path_parity first (liftPath first es)).symm
    simp only [liftCycle, List.dropLast_concat, cycleRead, pathRead_lift, closing, parity_append_one]
    cases parity es <;> cases e <;> simp

/-- The image consists exactly of the nonempty even edge words. -/
theorem mem_cycle_image_iff (edges : List Bool) :
    edges ∈ Set.range cycleRead ↔ edges ≠ [] ∧ parity edges = false := by
  constructor
  · rintro ⟨h, rfl⟩
    have ne : cycleRead h ≠ [] := by simp [cycleRead]
    exact ⟨ne, (cycleRead_lift_iff h.1 ne).mp (congrArg cycleRead (lift_cycleRead h))⟩
  · rintro ⟨ne, even⟩
    exact ⟨liftCycle false edges, (cycleRead_lift_iff false ne).mpr even⟩

/-- Either choice of starting height gives exactly one realization of each even word. -/
theorem unique_pinned_lift (first : Bool) {edges : List Bool}
    (nonempty : edges ≠ []) (even : parity edges = false) :
    ∃! h : Heights, h.1 = first ∧ cycleRead h = edges := by
  refine ⟨liftCycle first edges, ⟨rfl, (cycleRead_lift_iff first nonempty).mpr even⟩, ?_⟩
  rintro h ⟨pin, read⟩
  simpa only [pin, read] using (lift_cycleRead h).symm

/-- Constructive two-element parametrization of the unpinned fibre. -/
def liftsEquivBool {edges : List Bool} (nonempty : edges ≠ []) (even : parity edges = false) :
    {h : Heights // cycleRead h = edges} ≃ Bool where
  toFun h := h.val.1
  invFun first := ⟨liftCycle first edges, (cycleRead_lift_iff first nonempty).mpr even⟩
  left_inv h := Subtype.ext (by simpa only [← h.property] using lift_cycleRead h.val)
  right_inv _ := rfl

theorem number_of_lifts {edges : List Bool} (nonempty : edges ≠ []) :
    Nat.card {h : Heights // cycleRead h = edges} = if parity edges = false then 2 else 0 := by
  by_cases even : parity edges = false
  · rw [if_pos even, Nat.card_congr (liftsEquivBool nonempty even)]
    simp [Nat.card_eq_fintype_card]
  · haveI : IsEmpty {h : Heights // cycleRead h = edges} :=
      ⟨fun h => even ((mem_cycle_image_iff edges).mp ⟨h.val, h.property⟩).2⟩
    simp [even]

assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.pathRead_lift
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.lift_pathRead
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.liftPath_complement
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.path_parity
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.cycleRead_length
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.lift_cycleRead
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.cycleRead_lift_iff
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.mem_cycle_image_iff
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.unique_pinned_lift
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.liftsEquivBool
assert_kernel_only TetraStereo.Combinatorics.SharedTetherParity.number_of_lifts

end TetraStereo.Combinatorics.SharedTetherParity
