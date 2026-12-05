import TetraStereo.Engine.RingRootParity

namespace RootParityReplay
open TetraStereo.OneCenter TetraStereo.Engine RingRelativeTrees RingRootParity
open private RingAlkeneAuxiliary.Frame.expand from TetraStereo.Engine.RingAlkeneAuxiliary

private structure Row where
  mask : Nat
  values : List String
  deriving Lean.FromJson

private structure Case where
  name : String
  atoms : List String
  bonds : List (List Nat)
  p : Nat
  q : Nat
  face : Bool
  sites : List Nat
  rows : List Row
  deriving Lean.FromJson

private def symbol : Option (Option StereoOutcome) → String
  | none => "unavailable"
  | some none => "-"
  | some (some (.alkene .E)) => "E"
  | some (some (.alkene .Z)) => "Z"
  | some (some (.enantiomorphicDoubleBond .seqCis)) => "z"
  | some (some (.enantiomorphicDoubleBond .seqTrans)) => "e"
  | some (some other) => reprStr other

private def runCase (c : Case) : IO String := do
  let m : RawMolecule := {
    atoms := c.atoms.map fun a => .aliphatic (if a == "C" then .C else .H)
    bonds := c.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩ }
  let [f] := RingAlkeneAuxiliary.frames m | throw (IO.userError "target frame missing")
  unless (f.p,f.q) == (c.p,c.q) do throw (IO.userError "different endpoint orientation")
  let table := RingAlkeneAuxiliary.Frame.expand f (some c.face)
  let read := fun g => (table.lookup g).join
  let some fresh := route? m read c.p c.q [] [] | throw (IO.userError s!"{c.name}: fresh")
  let some entered := route? m read c.p c.q [c.q] [c.p] | throw (IO.userError s!"{c.name}: entered")
  let some forward := route? m read c.p c.q [] [c.p] | throw (IO.userError "forward")
  let some reverse := route? m read c.p c.q [c.q] [] | throw (IO.userError "reverse")
  let w := Comparison.mk fresh.plan entered.plan
  let law := discover? w
  let keys := c.sites.map fun v => signedKey (m.writtenNeighbors v)
  let ids := keys.map Prod.fst
  unless ids.Nodup && [fresh,entered,forward,reverse].all (fun r =>
    r.plan.support.all fun q => ids.contains (some q)) do throw (IO.userError "incorrect donor support")
  unless c.rows.map Row.mask == List.range (2^keys.length) do throw (IO.userError "incomplete mask table")
  let nonlinear := ["three-pairs","four-pairs"].contains c.name
  unless law.isNone == nonlinear do throw (IO.userError s!"{c.name}: unexpected affinity")
  let pairs := (keys.take (keys.length/2)).zip (keys.drop (keys.length/2))
  let patterns := if nonlinear then quotient? w pairs else none
  let mut differences := 0
  for row in c.rows do
    let obs := keys.zipIdx.map fun ((q,flip),i) => (q,row.mask.testBit i ^^ flip)
    let h : Model := fun q => (obs.lookup q).getD false
    let labels := [forward,reverse,fresh,entered].map fun r => symbol (r.plan.evaluate h)
    unless labels.length == row.values.length && (labels.zip row.values).all (fun (s,t) => t == "?" || s == t)
        && !labels.contains "unavailable" do
      throw (IO.userError s!"{c.name} mask {row.mask}: {labels} vs {row.values}")
    let delta := labels[2]! != labels[3]!
    if let some discovered := law then
      unless delta == discovered.value h do throw (IO.userError "incorrect parity law")
    if nonlinear then
      let some rows := patterns | throw (IO.userError "corresponding pairs insufficient")
      let bits := signature pairs h
      unless rows.contains (bits,delta) && !rows.contains (bits,!delta) do throw (IO.userError "nonfunctional quotient")
      let expected ← match bits with
        | [a,b,c] => pure (a == b && b != c)
        | [a,b,c,d] => pure (b != d && (a == b || c == d))
        | _ => throw (IO.userError "unexpected number of donor pairs")
      unless delta == expected do throw (IO.userError s!"{c.name} {bits} measured {delta} expected {expected}")
    if delta then differences := differences+1
  if nonlinear then
    let some rows := patterns | throw (IO.userError "relative table missing")
    let mut bestTrue := pairs.length+1
    let mut bestFalse := pairs.length+1
    for choices in List.range (3^pairs.length) do
      let mut es := []
      let mut pins := []
      for (pair,i) in pairs.zipIdx do
        let trit := (choices / 3^i) % 3
        if trit != 0 then
          es := observe pair.1 pair.2 (trit == 2) :: es
          pins := (i,trit == 2) :: pins
      let compatible := rows.filter fun (bits,_) => pins.all fun (i,v) => bits[i]? == some v
      let outcomes := (compatible.map Prod.snd).dedup
      for d in [false,true] do
        unless allowed rows pairs es d == outcomes.contains d do throw (IO.userError "relative observation projection")
      if outcomes == [true] then bestTrue := min bestTrue pins.length
      if outcomes == [false] then bestFalse := min bestFalse pins.length
    IO.println s!"{c.name}: {differences}/{c.rows.length} differ; {rows.length} relative patterns; minimum observed pairs to force difference {bestTrue}, agreement {bestFalse}"
    return "nonlinear"
  let some law := law | throw (IO.userError "missing affine law")
  let activeAtoms := c.sites.zip keys |>.filterMap fun (i,k) => if law.sites.any (fun q => some q == k.1) then some i else none
  let base : Model := fun q => ((keys.lookup q).getD false)
  let offset := law.value base
  if c.name == "saved-endo" then
    unless activeAtoms == [3,5,9,11] && !offset && differences == 8 do throw (IO.userError "saved parity witness")
    let [a,b,c,d] := keys | throw (IO.userError "expected four donors")
    for (x,y,z,t) in [(a,b,c,d),(a,c,b,d),(a,d,b,c)] do
      for k in [false,true] do
        let e := observe x y k
        unless RingRootParity.query [e] law.keys law.offset == .undetermined do throw (IO.userError "one relation suffices")
        for j in [false,true] do
          let r := observe z t j
          unless RingRootParity.query [e,r] law.keys law.offset == .forced (k != j) do throw (IO.userError "incorrect pair witness")
        unless RingRootParity.query [e,observe x y (!k)] law.keys law.offset == .inconsistent do throw (IO.userError "inconsistent pair")
  IO.println s!"{c.name}\t{keys.length}\t{activeAtoms}\t{offset}\t{differences}\t{c.rows.length}"
  return if activeAtoms.isEmpty then (if offset then "always" else "never") else "variable"

def run (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected oracle JSONL")
  IO.println "graph\tphysical_donors\tparity_atoms\twritten_offset\tdifferences\tassignments"
  let mut classes := []
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let c ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Case))
    classes := (← runCase c) :: classes
  if classes == ["nonlinear","nonlinear"] then return
  unless classes.length == 53 do throw (IO.userError "incomplete route panel")
  IO.println s!"{classes.count "variable"} variable, {classes.count "always"} always differ, {classes.count "never"} always agree"

end RootParityReplay

def main := RootParityReplay.run
