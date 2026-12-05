import TetraStereo.Engine.RingSaturatedComponentTotal

/-! Matched arms of an oxygen heterocycle. The cyclic and acyclic arms reach
the same element in the same comparison sphere. Both families are net neutral
and have explicit hydrogen vertices. -/
namespace MixedClosureBisector
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open private RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice

inductive Series where
  | ammoniumAlkoxide | iodane
  deriving Repr, DecidableEq

/-- The chosen ring path goes a bonds from atom 0 to the focus, then b
bonds to its duplicate. The other arm has b bonds to a real terminal atom.
Use a,b ≥ 1 and a+b ≥ 3. -/
private def molecule (series : Series) (a b : Nat) : RawMolecule := Id.run do
  let ringSize := a+b
  let terminal := ringSize+b-1
  let (entry,cap,spectators) : AtomSpec × AtomSpec × List AtomSpec := match series with
    | .ammoniumAlkoxide => (.aliphatic .O,{AtomSpec.aliphatic .O with charge := -1},
        [{AtomSpec.aliphatic .N with charge := 1}] ++ List.replicate 3 (.aliphatic .H))
    | .iodane => (.aliphatic .I,.aliphatic .I,[.aliphatic .F])
  let atoms := [entry] ++ List.replicate (terminal-1) (AtomSpec.aliphatic .C) ++ [cap] ++ spectators
  let ring := (List.range ringSize).map fun i => (i,(i+1)%ringSize)
  let arm := (List.range b).map fun i => (if i == 0 then a else ringSize+i-1,ringSize+i)
  let extra := terminal+1
  let side := match series with
    | .ammoniumAlkoxide => [(a,extra),(extra,extra+1),(extra,extra+2),(extra,extra+3)]
    | .iodane => [(0,extra)]
  let base := ring ++ arm ++ side
  let mut bonds := base
  let mut count := atoms.length
  for carbon in List.range' 1 (terminal-1) do
    let h := 4 - base.countP (fun (u,v) => u == carbon || v == carbon)
    bonds := bonds ++ (List.range h).map fun i => (carbon,count+i)
    count := count+h
  return { atoms := atoms ++ List.replicate (count-atoms.length) (AtomSpec.aliphatic .H)
           bonds := bonds.map fun (u,v) => ⟨u,v,.single⟩ }

/-- Check the actual raw formal charges, bond sums, and hydrogen inventory.
The iodane control permits a trivalent ring iodine and a monovalent terminal iodine. -/
private def completeValences (m : RawMolecule) : Bool :=
  (m.atoms.map (·.charge)).sum == 0 && m.atoms.zipIdx.all fun (atom,i) =>
    let degree := m.incidentBondOrderSum i
    match atom.element, atom.charge with
    | .H,0 | .F,0 => degree == 1
    | .C,0 | .N,1 => degree == 4
    | .O,0 => degree == 2
    | .O,-1 => degree == 1
    | .I,0 => degree == 1 || degree == 3
    | _,_ => false

private def reading? (series : Series) (a b : Nat) (metric : Metric) :
    Option (Ordering × Bool × Ordering × Bool) := do
  let m := molecule series a b
  guard (completeValences m)
  let view ← RingAlkeneAuxiliary.coreTree? m 0 []
  let path := List.range' 1 a
  let c ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  let keys ← keysAt? m 0 path metric view c
  let (_,ring) ← keys.find? (fun x => x.1 == (a+1)%(a+b))
  let (_,chain) ← keys.find? (fun x => x.1 == a+b)
  let [(slot,n)] := ring.sourceNodes.flatten.filter (fun e => e.2.forcedLeaf) | none
  guard (n.atom == 0 && n.provenance == .ringDuplicate 0 && slot.length+1 == b)
  let observed := ring.rule1b.flatten.filter fun e => e.1 == slot
  guard (observed == [(slot,if metric == .construction then 0 else a)])
  let replaced := ring.rule1b.map fun row => row.map fun (address,value) =>
    (address,if address == slot then b else value)
  guard (replaced == chain.rule1b)
  return (compareSparseCanonicalLayers compareCIPAtomicLabel ring.rule1a chain.rule1a,
    duplicateSlots ring == duplicateSlots chain,
    compareSparseCanonicalLayers compareRule1bRootDistance ring.rule1b chain.rule1b,
    (ranks? keys).isSome)

/-- Build a new primary digraph at the physical comparison carbon. The ring
arm now reaches the original heteroatom as a real occurrence. -/
private def freshOrder? (series : Series) (a b : Nat) (metric : Metric) : Option (Ordering × Bool) := do
  let m := molecule series a b
  let view ← RingAlkeneAuxiliary.coreTree? m a []
  let keys ← keysAt? m a [] metric view ⟨view,none⟩
  let ringAtom := (a+1)%(a+b)
  let chainAtom := a+b
  let (_,ring) ← keys.find? (fun x => x.1 == ringAtom)
  let (_,chain) ← keys.find? (fun x => x.1 == chainAtom)
  let rs ← RingRawForkExchange.rawRanks? m a [] metric
  let ringRay ← rs.find? (fun r => r.atom == ringAtom)
  let chainRay ← rs.find? (fun r => r.atom == chainAtom)
  return (compareSparseCanonicalLayers compareCIPAtomicLabel ring.rule1a chain.rule1a,
    decide (chainRay.priority < ringRay.priority))

private def expected (metric : Metric) (a b : Nat) :=
  some (Ordering.eq,false,if metric == .construction then .gt else compare b a,false)

theorem three_positions (series : Series) (metric : Metric) :
    reading? series 1 2 metric = expected metric 1 2 ∧
    reading? series 2 2 metric = expected metric 2 2 ∧
    reading? series 2 1 metric = expected metric 2 1 := by
  cases series <;> cases metric <;> decide +kernel

theorem primary_at_refusal (series : Series) (metric : Metric) :
    freshOrder? series 2 1 metric = some (.gt,true) := by
  cases series <;> cases metric <;> decide +kernel

def replay (maxSize : Nat) : IO Unit := do
  let mut count := 0
  for series in [Series.ammoniumAlkoxide,.iodane] do
    for size in List.range' 3 (maxSize-2) do
      for a in List.range' 1 (size-1) do
        let b := size-a
        for metric in [Metric.construction,.auxiliary] do
          unless reading? series a b metric == expected metric a b do
            throw (IO.userError s!"{repr series}, size {size}, a={a}, b={b}, {repr metric}")
          unless freshOrder? series a b metric == some (.gt,true) do
            throw (IO.userError s!"fresh root: {repr series}, a={a}, b={b}, {repr metric}")
          count := count+1
  IO.println s!"{count} fixed-tree comparisons and {count} fresh-root rank checks through ring size {maxSize}"

/-- Export the exact tested atom and bond records and one carrier frame to
the pinned Centres adapter for independent primary-site comparisons. -/
def exportPrimary : IO Unit := do
  for series in [Series.ammoniumAlkoxide,.iodane] do
    for (a,b) in [(1,2),(2,2),(2,1)] do
      let m := molecule series a b
      IO.println s!"case {repr series} {a} {b}"
      IO.println "centres-1.0"
      for (atom,i) in m.atoms.zipIdx do
        IO.println s!"a {m.atomZAt i} 0 {atom.charge}"
      for bond in m.bonds do IO.println s!"b {bond.source} {bond.target}"
      IO.println s!"f {a} R {String.intercalate " " ((m.writtenNeighbors a).map toString)}"

end MixedClosureBisector

assert_kernel_only MixedClosureBisector.three_positions
assert_kernel_only MixedClosureBisector.primary_at_refusal

def main (args : List String) : IO Unit := do
  match args with
  | [] => MixedClosureBisector.replay 8
  | ["--centres"] => MixedClosureBisector.exportPrimary
  | _ => throw (IO.userError "expected no arguments or --centres")
