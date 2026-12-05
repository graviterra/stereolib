import TetraStereo.Engine.RingMultipleBondOrigins

/-! Exercise a fresh sibling, an incoming-edge return, and a nonparent
closure across the same physical multiple bond. -/
namespace MultipleBondOriginsReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open private RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Ring atoms follow their written cycle. Vertex 3 carries fluorine, and
the varied bond is 4–5. Complete the ordinary neutral valences with H. -/
private def ring (n : Nat) (kind : ParsedBondKind) (hetero : Bool) : RawMolecule := Id.run do
  let mut atoms := (List.range n).map fun i => AtomSpec.aliphatic (if hetero && i == 0 then .O else .C)
  let mut bonds : List RawBond := (List.range n).map fun i =>
    ⟨i,(i+1)%n,if i == 4 then kind else .single⟩
  bonds := bonds ++ [⟨3,n,.single⟩]
  atoms := atoms ++ [AtomSpec.aliphatic .F]
  for i in List.range n do
    let hydrogens := if i == 3 then 1 else if hetero && i == 0 then 0
      else if i == 4 || i == 5 then (match kind with | .double => 1 | .triple => 0 | _ => 2) else 2
    for _ in List.range hydrogens do
      bonds := bonds ++ [⟨i,atoms.length,.single⟩]
      atoms := atoms ++ [AtomSpec.aliphatic .H]
  return {atoms,bonds}

private def checkCopies (m : RawMolecule) (root : Nat) (path : List Nat) (target copies : Nat)
    (expect focus : List Nat) (aux : Nat) : IO Unit := do
  let some view := RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root)
    | throw (IO.userError "tree construction failed")
  let some c := RingTwoSidedDonors.follow? path ⟨view,none⟩ | throw (IO.userError "unreachable test path")
  let ns := (m.canonicalChildren (RingAlkeneAuxiliary.source c.tree)).filter fun q =>
    q.atom == target && (match q.provenance with | .multipleBondDuplicate _ => true | _ => false)
  unless ns.length == copies do throw (IO.userError s!"expected {copies} positive copies at {path}")
  for q in ns do
    let some o := bondOrigin? view q | throw (IO.userError s!"missing origin at {path}")
    unless o.history.reverse == expect && o.atom == target && o.provenance == CanonicalNodeProvenance.realAtom &&
        distance? .construction view focus.reverse 99 q == some (expect.length-1) &&
        distance? .auxiliary view focus.reverse 99 q == some aux do
      throw (IO.userError s!"incorrect origin or distance at {path}, actual origin {o.history.reverse}")

private def run : IO Unit := do
  let mut molecules := 0
  let mut positiveCopies := 0
  let mut rankRows := 0
  for (kind,smallest,copies) in [(ParsedBondKind.double,6,1),(.triple,8,2)] do
    for size in List.range' smallest 7 do
      for hetero in [false,true] do
        let m := ring size kind hetero
        let near := (List.range' 5 (size-5)).reverse
        -- Atom 5 also has a shorter route in the six-membered ring.
        let focus := 0 :: near
        checkCopies m 0 [1,2,3,4] 5 copies [0,1,2,3,4,5] focus (5+near.length)
        checkCopies m 0 (near ++ [4]) 5 copies focus focus 0
        let around := [3,2,1,0] ++ near
        checkCopies m 4 around 4 copies [4] (4::around) around.length
        for metric in [Metric.construction,.auxiliary] do
          let some rays := RingRawForkExchange.rawRanks? m 3 [] metric | throw (IO.userError "missing raw ranks")
          let ranks := rays.map fun r => (r.atom,r.priority)
          unless ranks.contains (size,3) && ranks.contains (4,2) &&
              ranks.contains (2,1) && ranks.any (fun (a,r) => a > size && r == 0) do
            throw (IO.userError s!"wrong priorities {ranks}")
          rankRows := rankRows+1
        molecules := molecules+1
        positiveCopies := positiveCopies+3*copies
  IO.println s!"{molecules} explicit-valence rings passed: {positiveCopies} copy occurrences, {2*positiveCopies} distances, {rankRows} full CHF rank rows."
#eval run

end MultipleBondOriginsReplay
