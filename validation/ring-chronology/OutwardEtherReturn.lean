import TetraStereo.Engine.RingOutwardMixedLayer

namespace OutwardEtherReturn
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open private coreTree? source from TetraStereo.Engine.RingAlkeneAuxiliary
open private compare? from TetraStereo.Engine.RingAuxiliaryClosureChoice

/-- Saturated cyclic ether with a methanolate substituent. Root 0 is the
ether oxygen. The substituted carbon f has two outward CH2 ligands. One
reaches the ring oxygen and one reaches the terminal anionic oxygen. -/
private def ether (f : Nat) : RawMolecule := Id.run do
  let cs := (List.range (f+2)).map (·+1)
  let atoms := [AtomSpec.aliphatic .O] ++ cs.map (fun _ => AtomSpec.aliphatic .C) ++
    [{element := .O, charge := -1}]
  let heavy := ((List.range f).map fun j => (j,j+1)) ++ [(f,f+1),(f+1,0),(f,f+2),(f+2,f+3)]
  let hs := cs.flatMap fun a => if a == f then [a] else [a,a]
  let bonds := heavy ++ (hs.zipIdx.map (fun (a,k) => (a,atoms.length+k)))
  return {
    atoms := atoms ++ hs.map (fun _ => AtomSpec.aliphatic .H)
    bonds := bonds.map (fun (a,b) => ⟨a,b,.single⟩)}

private def armSlots? (k : CanonicalBranchKey) (o : Nat) := do
  let ns ← k.sourceNodes[1]?
  let ds ← k.rule1b[1]?
  let [(addr,n)] := ns.filter (fun (x : CanonicalSourceEntry) => x.2.atom == o) | none
  return (n.provenance,← ds.lookup addr)

private structure Reading where
  copied : Nat
  real : Nat
  rule1b : Ordering
  rule2 : Ordering
  certificate : Bool
  order : Ordering
  guarded : Option Ordering
  deriving DecidableEq, Repr

private def read? (f : Nat) (metric : Metric) : Option Reading := do
  let m := ether f
  let v ← coreTree? m 0 []
  let path := (List.range f).map (·+1)
  let c ← RingTwoSidedDonors.follow? path ⟨v,none⟩
  let ks ← keysAt? m 0 path metric v c
  let x ← ks.lookup (f+1)
  let y ← ks.lookup (f+2)
  guard (compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a == Ordering.eq)
  let (.ringDuplicate 0,d) ← armSlots? x 0 | none
  let (.realAtom,s) ← armSlots? y (f+3) | none
  let rule := compareSparseCanonicalLayers compareRule1bRootDistance x.rule1b y.rule1b
  let result ← compareCanonicalBranchKeys? x y
  let isotope := compareSparseCanonicalLayers compare x.rule2 y.rule2
  let l ← RingOutwardMixedLayer.rows? x
  let r ← RingOutwardMixedLayer.rows? y
  let rows (oxygen : Option Nat) : List RingOutwardMixedLayer.Row :=
    [[([],none)],[([0],oxygen),([1],none),([2],none)]]
  guard (l == rows (some 0) && r == rows none)
  let focusDepth := if metric == .construction then 0 else f
  guard (RingOutwardMixedLayer.table focusDepth 1 l == x.rule1b &&
    RingOutwardMixedLayer.table focusDepth 1 r == y.rule1b)
  return ⟨d,s,rule,isotope,RingOutwardMixedLayer.tableCheck f 1 l r,result,compare? x y⟩

private def predicted (f : Nat) : Bool :=
  let ok := decide (f < 2)
  let rule := compare 2 f
  let final := if rule == .eq then .lt else rule
  read? f .construction == some ⟨0,2,.gt,.lt,ok,.gt,none⟩ &&
    read? f .auxiliary == some ⟨f,2,rule,.lt,ok,final,none⟩

theorem triangle : predicted 1 = true := by decide +kernel
theorem square : predicted 2 = true := by decide +kernel
theorem pentagon : predicted 3 = true := by decide +kernel
theorem octagon : predicted 6 = true := by decide +kernel

#eval show IO Unit from do
  for f in [1,2,3,6] do
    let m := ether f
    let atoms := m.atoms.zipIdx.map fun (a,k) => s!"{m.atomZAt k}:{a.charge}"
    let bonds := m.bonds.map fun b => s!"{b.source}:{b.target}"
    IO.println s!"ether\t{f}\t{String.intercalate "," atoms}\t{String.intercalate "," bonds}"
    IO.println s!"size={f+2} construction={repr (read? f .construction)} focused={repr (read? f .auxiliary)}"

end OutwardEtherReturn
assert_kernel_only OutwardEtherReturn.triangle
assert_kernel_only OutwardEtherReturn.square
assert_kernel_only OutwardEtherReturn.pentagon
assert_kernel_only OutwardEtherReturn.octagon
