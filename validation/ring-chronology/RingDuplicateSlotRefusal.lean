import TetraStereo.Engine.RingValenceRankTotal

/-! Compare cyclopropyl and heptan-4-yl at CHF, with unused carbon hydrogens
omitted or explicit. The three-carbon path to a cyclopropyl duplicate has the
same carbon labels as the acyclic path to a real terminal carbon. -/
namespace RingDuplicateSlotRefusal
open TetraStereo.OneCenter TetraStereo.Engine
open RawMolecule
open private RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice

private def molecule (explicitH : Bool) : RawMolecule := Id.run do
  let atoms := [Element.C,.F,.H] ++ List.replicate 10 Element.C
  let base : List (Nat × Nat) :=
    [(0,1),(0,2),(0,3),(0,6),(3,4),(4,5),(5,3),(6,7),(7,8),(8,9),(6,10),(10,11),(11,12)]
  let mut count := atoms.length
  let mut bonds := base
  if explicitH then
    for a in List.range' 3 10 do
      let h := 4 - base.countP (fun (u,v) => a == u || a == v)
      bonds := bonds ++ (List.range h).map fun i => (a,count+i)
      count := count+h
  return { atoms := (atoms ++ List.replicate (count-atoms.length) Element.H).map AtomSpec.aliphatic
           bonds := bonds.map fun (u,v) => ⟨u,v,.single⟩ }

private def readings? (explicitH : Bool) (metric : RingAuxiliaryClosureChoice.Metric) :
    Option (Ordering × Bool × Bool) := do
  let m := molecule explicitH
  let view ← RingAlkeneAuxiliary.coreTree? m 0 []
  let ks ← RingAuxiliaryClosureChoice.keysAt? m 0 [] metric view ⟨view,none⟩
  let (_,ring) ← ks.find? (fun x => x.1 == 3)
  let (_,chain) ← ks.find? (fun x => x.1 == 6)
  return (compareSparseCanonicalLayers compareCIPAtomicLabel ring.rule1a chain.rule1a,
    duplicateSlots ring == duplicateSlots chain, (RingRawForkExchange.rawRanks? m 0 [] metric).isSome)

theorem omitted_hydrogens_refuse (metric : RingAuxiliaryClosureChoice.Metric) :
    readings? false metric = some (.eq,false,false) := by cases metric <;> decide +kernel

theorem explicit_hydrogens_rank (metric : RingAuxiliaryClosureChoice.Metric) :
    readings? true metric = some (.lt,false,true) := by cases metric <;> decide +kernel

/-- The full-valence hypothesis distinguishes the two spellings in the
actual intake. The ring and the acyclic competitor are the same in both. -/
theorem admission_boundary (explicitH : Bool) :
    RingAlkeneConfiguration.supported (molecule explicitH) = explicitH := by
  cases explicitH <;> decide +kernel

private def fluorooxirane : RawMolecule :=
  { atoms := ([Element.C,.C,.O,.F,.H,.H,.H]).map AtomSpec.aliphatic
    bonds := ([(0,1),(1,2),(2,0),(0,3),(0,4),(1,5),(1,6)] : List (Nat × Nat)).map
      fun (u,v) => ⟨u,v,.single⟩ }

/-- Direct reads from both carbons and from terminal H/F construction roots,
including a site reached through oxygen next to a ring closure. -/
theorem fluorooxirane_tables (metric : RingAuxiliaryClosureChoice.Metric) :
    RingAlkeneConfiguration.supported fluorooxirane = true ∧
    ([(0,[]),(1,[]),(4,[0]),(3,[0,2,1])] : List (Nat × List Nat)).all
      (fun (r,path) => (RingRawForkExchange.rawRanks? fluorooxirane r path metric).map List.length == some 4)
      = true := by cases metric <;> decide +kernel

end RingDuplicateSlotRefusal
assert_kernel_only RingDuplicateSlotRefusal.omitted_hydrogens_refuse
assert_kernel_only RingDuplicateSlotRefusal.explicit_hydrogens_rank
assert_kernel_only RingDuplicateSlotRefusal.admission_boundary
assert_kernel_only RingDuplicateSlotRefusal.fluorooxirane_tables
