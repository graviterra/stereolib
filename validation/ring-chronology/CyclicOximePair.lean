import CyclicOximeLaw
import TetraStereo.Engine.PublicAPI

namespace CyclicOximePair
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime

private def carbon := AtomSpec.aliphatic .C

/-- C0 is the imine carbon, r/2 the tetrahedron and r the imine N. -/
private def raw (r length : Nat) (rev : Bool) : RawMolecule :=
  let ring := (List.range r).map fun i => (⟨i,(i+1)%r,.single⟩ : RawBond)
  let chain := (List.range length).map fun i => (⟨if i == 0 then r/2 else r+1+i,r+2+i,.single⟩ : RawBond)
  let bonds := ring ++ [⟨0,r,.double⟩,⟨r,r+1,.single⟩] ++ chain
  {atoms := List.replicate r carbon ++ [.aliphatic .N,.aliphatic .O] ++ List.replicate length carbon,
   bonds := if rev then bonds.reverse.map (fun e => ⟨e.target,e.source,e.kind⟩) else bonds}

private def coords (m : RawMolecule) (r : Nat) (oxygenUp wedgeOut mirror : Bool) : Option SpatialConfiguration := do
  let center := r/2
  let [h] := (m.writtenNeighbors center).filter (fun i => m.atomZAt i == 1) | none
  let side : ℚ := if oxygenUp then 1 else -1
  let wedge : ℚ := if wedgeOut then 1 else -1
  let point (i : Nat) : CartesianPoint3 :=
    if i == 0 then ⟨3,0,0⟩ else if i == center then ⟨-3,0,0⟩
    else if i == 1 then ⟨if r == 4 then 0 else 2,1,0⟩
    else if i == r-1 then ⟨if r == 4 then 0 else 2,-1,0⟩
    else if i == center-1 then ⟨-2,1,0⟩ else if i == center+1 then ⟨-2,-1,0⟩
    else if i == r then ⟨5,0,0⟩ else if i == r+1 then ⟨6,side,0⟩
    else if i == r+2 then ⟨-4,1,wedge⟩ else if i == h then ⟨-4,-1,-wedge⟩ else ⟨0,0,0⟩
  return ⟨(List.range m.atomCount).map (fun i => if mirror then (point i).reflectX else point i)⟩

/-- Append two or three methyls to the terminal carbon of the stem. -/
private def forked (r chain children : Nat) : RawMolecule :=
  let parent := raw r chain false
  let tip := parent.atomCount - 1
  {parent with atoms := parent.atoms ++ List.replicate children carbon,
               bonds := parent.bonds ++ (List.range children).map fun i => ⟨tip,tip+1+i,.single⟩}

private def checkSeries (r chain : Nat) (sample : RawMolecule) (hasFork : Bool) : IO Unit := do
  let m := sample.withExplicitHydrogens
  let some f := frame? m r 0 | throw (IO.userError s!"unresolved constitution: {r}/{chain}")
  let center := r/2
  let [h] := (m.writtenNeighbors center).filter (fun i => m.atomZAt i == 1) | throw (IO.userError "missing H")
  let a := if f.first == 1 then center-1 else center+1
  let b := if f.first == 1 then center+1 else center-1
  let crossed := decide (center ≤ chain)
  let tail := r+2
  let expectedOrders : Orders := if hasFork && !crossed then
      CyclicOximeLaw.earlyForkOrders a b tail h
    else CyclicOximeLaw.straightOrders a b tail h crossed
  unless f.orders == expectedOrders do
    throw (IO.userError s!"computed orders: {r}/{chain} {repr f.orders}")
  for oh in [true,false] do
    for wedge in [true,false] do
      for mirror in [false,true] do
        let some g := coords m r oh wedge mirror | throw (IO.userError "coordinates")
        let right := (oh == wedge) != mirror
        let expected : Report := ⟨center,if right != crossed then .seqCis else .seqTrans,if right then .R else .S⟩
        unless f.read? m g == some expected do throw (IO.userError s!"geometry: {r}/{chain} {oh} {wedge} {mirror}")
        if oh && wedge && !mirror then
          unless ringCyclicOximeReport? m g 0 r == some expected &&
              (ringMancude1966PlanarReadings? m g 0 r).isNone do throw (IO.userError "raw public report")
          let sameFace := g.positions.set f.oxygen ⟨6,0,0⟩
          unless (f.read? m ⟨sameFace⟩).isNone do throw (IO.userError "collinear OH")
          let flat := (g.positions.set (r+2) ⟨-4,1,0⟩).set h ⟨-4,-1,0⟩
          unless (f.read? m ⟨flat⟩).isNone do throw (IO.userError "flat tetrahedron")

#eval show IO Unit from do
  for r in [4,6,8,10,12] do
    for chain in List.range (r/2+1) do
      for rev in [false,true] do checkSeries r (chain+1) (raw r (chain+1) rev) false
  for r in [4,6,8,10] do
    for t in List.range (r/2+1) do
      for children in [2,3] do checkSeries r (t+1) (forked r (t+1) children) true
  IO.println "50 straight-chain inputs and 36 branched inputs, 688 local frames. Published 4-methylcyclohexanone oxime: (1seqCis,4R); reflected: (1seqTrans,4S). On the published local geometry n-propyl gives (1seqTrans,4R), isopropyl (1seqCis,4R). All four compiled orders matched the stem-length prediction in every input."

end CyclicOximePair
