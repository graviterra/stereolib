import PendantDonorTransfer
import TetraStereo.Engine.RingCoreDistance

/-! Compare a shared donor with two single-bond openings of its ring. -/
namespace RingOpeningDonor
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open private skeleton from PendantDonorTransfer
open private comparisonRoot? tetraOrderIn? incidentAt? source forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Replace the selected bond by two methyl caps, preserving the valence
and heavy-atom coordination of the original endpoints. -/
def cutAndCap (m : RawMolecule) (a b : Nat) : RawMolecule :=
  let edges := m.bonds.filter (fun e => !((e.source == a && e.target == b) || (e.source == b && e.target == a)))
  let k := m.atomCount
  let c := AtomSpec.aliphatic .C
  ({m with atoms := m.atoms ++ [c,c], bonds := edges ++ [⟨a,k,.single⟩,⟨b,k+1,.single⟩]} : RawMolecule).withExplicitHydrogens

private def opened (right : Bool) :=
  let (a,b) := if right then (4,5) else (6,7)
  cutAndCap (skeleton .neutral true) a b

private def rayPair? (m : RawMolecule) (direct right once : Bool) := do
  let root := if direct then 2 else 0
  let path := if direct then [] else if right then [6,7,2] else [4,5,2]
  let t ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root)
  let edge := RingCoreCopies.joins [(0,1)]
  let view := if direct then t else RingCoreCopies.project edge (fun a b => once && edge a b) t
  let sides ← incidentAt? path none view
  let ray := fun i => do
    let [t] := sides.filter (fun t => (source t).atom == i) | none
    return RingAlkeneLocality.atomicLayers m (2*m.atomCount+3) (forwardTree t)
  return (← ray (if right then 7 else 5), ← ray 8)

private def cmp := compareSparseCanonicalLayers compareCIPAtomicLabel

open private strict_take from TetraStereo.Engine.RingCoreDistance
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity
open LocalizedGenericMarkedRecalculation (Geometry readback?)

private abbrev Rows := List (List CanonicalAtomicEntry)
private def prefixRows (n : Nat) (pair : Rows × Rows) := (pair.1.take n,pair.2.take n)

/-- Any two comparisons with the same addressed rows through a strict Rule
1a decision give the same full order, whatever either deeper forest contains. -/
theorem transfer {a b : Rows × Rows} {n : Nat} (same : prefixRows n a = prefixRows n b)
    (strict : cmp (prefixRows n a).1 (prefixRows n a).2 ≠ .eq) :
    cmp a.1 a.2 = cmp b.1 b.2 := by
  have other := same ▸ strict
  exact (strict_take _ n _ _ strict).trans
    ((congrArg (fun p : Rows × Rows => cmp p.1 p.2) same).trans (strict_take _ n _ _ other).symm)

private def ring := PendantDonorTransfer.molecule .neutral true

private def directOrder? (m : RawMolecule) := do
  let t ← comparisonRoot? m 2
  tetraOrderIn? m t (canonicalCenterRoot 2)

/-- Transport the four original donor neighbours from either open control
back to the intact ring. The donor hydrogen was renumbered by adding caps. -/
private def donorAtom (i : Nat) := if i == 20 then 18 else i

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem direct_orders (right : Bool) : directOrder? (opened right) =
    some (if right then [7,8,5,20] else [5,8,7,20]) := by cases right <;> decide +kernel

theorem intact_direct_tie : directOrder? ring = none := by decide +kernel

/-- At both occurrences the retained order equals its own open-chain reference.
Omitting the target copies swaps the first two atoms. -/
theorem matches_open_iff (right once : Bool) :
    PendantDonorTransfer.donorOrder ring (!right) once =
      (directOrder? (opened right)).map (List.map donorAtom) ↔ once = false := by
  rw [direct_orders]
  unfold ring
  rw [PendantDonorTransfer.orders]
  cases right <;> cases once <;> decide

private def sameRows (right once : Bool) := do
  let r ← rayPair? ring false right once
  let o ← rayPair? (opened right) false right once
  let n := if once then 4 else 5
  let p := prefixRows n r
  return p == prefixRows n o && r.1.take (n-1) == r.2.take (n-1) &&
    cmp p.1 p.2 == (if once then Ordering.lt else Ordering.gt)

private def anchoredRows (right : Bool) := do
  let r ← rayPair? ring false right false
  let d ← rayPair? (opened right) true right false
  return prefixRows 5 r == prefixRows 5 d

private def checkRows : IO Unit := do
  for right in [false,true] do
    unless anchoredRows right == some true do throw (IO.userError "direct ring-opening rows differ")
    for once in [false,true] do
      unless sameRows right once == some true do throw (IO.userError "ring-opening rows differ")
#eval checkRows

/-- For arbitrary positions, including missing or coplanar configurations,
the retained ring reading reproduces the open-chain donor hand. Removing
the copies reverses every measurable hand. -/
theorem hand_transfer (right once : Bool) (g : Geometry) :
    (PendantDonorTransfer.donorOrder ring (!right) once).bind (readback? g) =
      let reference := (directOrder? (opened right)).bind (readback? (g ∘ donorAtom))
      if once then reference.map RS.swap else reference := by
  rw [direct_orders]
  unfold ring
  rw [PendantDonorTransfer.orders]
  cases right <;> cases once
  · rfl
  · exact relative_readback g (xs := [5,8,7,18]) (ys := [8,5,7,18])
      (.swap _ _ _) rfl (by decide)
  · rfl
  · exact relative_readback g (xs := [7,8,5,18]) (ys := [8,7,5,18])
      (.swap _ _ _) rfl (by decide)

end RingOpeningDonor
assert_kernel_only RingOpeningDonor.transfer
assert_kernel_only RingOpeningDonor.direct_orders
assert_kernel_only RingOpeningDonor.intact_direct_tie
assert_kernel_only RingOpeningDonor.matches_open_iff
assert_kernel_only RingOpeningDonor.hand_transfer
