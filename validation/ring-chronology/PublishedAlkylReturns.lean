import TetraStereo.Engine.RingEndocyclicClosure

/-! Published ring-cis 1-alkylcyclooctenes. The planar observation is
transcribed from the drawings. The two endpoint rankings use molecular keys. -/
namespace PublishedAlkylReturns
open TetraStereo.OneCenter TetraStereo.Engine RingEndocyclicClosure RingMonoalkeneReport

/-- At the substituted endpoint, assume a single choice of root convention
across straight homologues. For any ring with k methylene rows, an observation
that favors the ring beyond the crossover forces that same ordering for every
positive chain length under that convention. -/
private def pendantOrder (entered : Bool) (t k : Nat) :=
  compare (Exocyclic.chainProfile t [1,1,1])
    (Exocyclic.chainProfile k (if entered then [0,0,0] else [6,6,1]))

theorem transfer (entered : Bool) (w k : Nat) (sensitive : k < w+1)
    (observed : pendantOrder entered w k = .lt) :
    entered = false ∧ ∀ t, pendantOrder entered t k = .lt := by
  cases entered with
  | false => exact ⟨rfl, fun t => (straight_profiles t k).1⟩
  | true =>
    have contrary : pendantOrder true w k = .gt := by
      simpa [pendantOrder,sensitive] using (straight_profiles w k).2
    simp_all

private def cyclooctene (length : Nat) : RawMolecule :=
  let cycle := (List.range 8).map fun i =>
    (⟨i,(i+1)%8,if i == 0 then .double else .single⟩ : RawBond)
  let pendant := (List.range length).map fun i =>
    (⟨if i == 0 then 0 else 7+i,8+i,.single⟩ : RawBond)
  let m : RawMolecule := {atoms := List.replicate (8+length) (.aliphatic .C), bonds := cycle ++ pendant}
  m.withExplicitHydrogens

/-- Take full molecular keys, locate their first unequal prefix, and also
check that the full comparator retains the order seen at that sphere. -/
private def firstDifference? (m : RawMolecule) (hist : List Nat) (ring other : Nat) : Option (Nat × Bool) := do
  let a ← armKey? m hist ring
  let b ← armKey? m hist other
  let order : Ordering := rule1a a b
  guard (order != .eq)
  let cmpAt : Nat → Ordering := fun d => RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
    (a.rule1a.take d) (b.rule1a.take d)
  let depth ← (List.range' 1 (max a.rule1a.length b.rule1a.length)).find? fun d => cmpAt d != .eq
  guard (cmpAt depth == order)
  return (depth, order == .gt)

def run : IO Unit := do
  IO.println "chain\troot\tsubstituted_sphere\tsubstituted_senior\tother_sphere\tcis_label"
  for length in [6,7,8,10] do
    let m := cyclooctene length
    let [h] := ((m.writtenNeighbors 1).erase 0).erase 2 | throw (IO.userError "missing hydrogen")
    unless (m.atoms[h]?).map (·.element) == some .H do throw (IO.userError "unexpected alkene ligand")
    for entered in [false,true] do
      let some (d,left) := firstDifference? m (if entered then [1,0] else [0]) 7 8
        | throw (IO.userError "substituted end unresolved")
      let some right := firstDifference? m (if entered then [0,1] else [1]) 2 h
        | throw (IO.userError "H-bearing end unresolved")
      let label := descriptor true left right.2
      unless (d == min 8 (length+1) && left == (!entered || length ≤ 6) && right == (1,true)) do
        throw (IO.userError s!"unexpected comparison for length {length}, entered {entered}")
      IO.println (String.intercalate "\t" [toString length,if entered then "entered" else "fresh",
        toString d,if left then "ring" else "alkyl",toString right.1,if label == .Z then "Z" else "E"])

end PublishedAlkylReturns
assert_kernel_only PublishedAlkylReturns.transfer
def main : IO Unit := PublishedAlkylReturns.run
