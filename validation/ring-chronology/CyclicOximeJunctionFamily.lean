import CyclicOximePendantConformers
import TetraStereo.Engine.RingOximeClosureFamily

namespace CyclicOximeJunctionFamily
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary RawMolecule
open RingOximeClosureChoices LocalizedGenericMarkedRecalculation
open CyclicOximePendantConformers (Sample molecule)
open private coreTree? children source from TetraStereo.Engine.RingAlkeneAuxiliary

/- Uniform policies can agree even if a mixed comparison is strict. -/
private def diagonalControl : IO Unit := do
  let g : Geometry := fun i => ([⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] : List CartesianPoint3)[i]?
  let l : RingAlkeneDonors.Tree := .node (.fixed [0,1,2,3]) .nil
  let r : RingAlkeneDonors.Tree := .node (.fixed [1,0,2,3]) .nil
  let cmp := fun x y => RingAlkeneDonors.compareTrees? 2 x y g
  let some base := cmp l l | throw (IO.userError "unreadable reference")
  let some cross := cmp l r | throw (IO.userError "unreadable mixed case")
  unless base.score == 0 && cmp r r == some base && cross.score != 0 && (mixed? 2 g l r l r).isNone do
    throw (IO.userError "independent choices failed to distinguish a uniform-policy tie")
  IO.println "Both uniform controls tie. The mixed choice is strict and the consensus reader refuses."

private def variantSites (m : RawMolecule) (v : CanonicalSourceTree) :
    Nat → CanonicalSourceTree → List (List Nat × List Nat × List Nat)
  | 0,_ => []
  | d+1,t =>
    let rows := match site? m 0 v t .construction, site? m 0 v t .auxiliary with
      | some (.fixed a),some (.fixed b) => if a == b then [] else [((source t).history.reverse,a,b)]
      | _,_ => []
    rows ++ (children t).flatMap (variantSites m v d)

private def origins (v : CanonicalSourceTree) (focus : List Nat) :
    Nat → CanonicalSourceTree → List (Nat × Nat × Nat)
  | 0,_ => []
  | d+1,t =>
    let n := source t
    match n.provenance with
    | .ringDuplicate _ =>
      (do return (n.atom,← RingAuxiliaryClosureChoice.distance? .construction v focus 0 n,
        ← RingAuxiliaryClosureChoice.distance? .auxiliary v focus 0 n) : Option (Nat × Nat × Nat)).toList
    | _ => (children t).flatMap (origins v focus d)

/- Check the hand table once per distinct raw graph. Its theorem then ranges
over every geometry with the required frames. -/
#eval show IO Unit from do
  diagonalControl
  let input := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-pendant-conformers.jsonl"
  let rows := ((← IO.FS.readFile input).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← rows.mapM fun row => IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson?)
  for name in ["fused","bridged","methyl-fused","methyl-bridged"] do
    let some s := samples.find? fun s => s.name == name && s.seed == 42 | throw (IO.userError name)
    let m ← molecule s
    let some j := RingOximeClosureFamily.joint? m 0 4 | throw (IO.userError s!"missing public graph certificate for {name}")
    let c := j.table
    let some tree := coreTree? m 0 [(0,4)] | throw (IO.userError "missing tree")
    let v := RingCoreCopies.project (RingCoreCopies.joins [(0,4)]) (RingCoreCopies.joins []) tree
    let mut counts := []
    for ray in [c.first,c.second] do
      let some a := arm? m 0 ray v .construction | throw (IO.userError "construction")
      let some b := arm? m 0 ray v .auxiliary | throw (IO.userError "auxiliary")
      counts := counts ++ [(variants a b).length]
    let [first] := (children v).filter (fun t => (source t).atom == c.first) | throw (IO.userError "first arm")
    let [(path,a,b)] := variantSites m v (m.atomCount+2) first | throw (IO.userError "changed sites")
    unless counts == [2,2] && a != b do throw (IO.userError "expected an independently sensitive junction per arm")
    let some cursor := RingTwoSidedDonors.follow? path.tail ⟨v,none⟩ | throw (IO.userError "focus")
    let origin (ray : Nat) := ((children cursor.tree).filter (fun t => (source t).atom == ray)).flatMap
      (origins v (source cursor.tree).history (m.atomCount+2))
    let [_,x,y,_] := a | throw (IO.userError "ranked rays")
    let [(o,dx,ax)] := origin x | throw (IO.userError "first origin")
    let [(p,dy,ay)] := origin y | throw (IO.userError "second origin")
    unless dx < dy && ay < ax do throw (IO.userError "the origin distances failed to exchange order")
    IO.println s!"{name}: rays {x}/{y} duplicate {o}/{p}. Construction distances {dx}/{dy}, auxiliary distances {ax}/{ay}."
    IO.println s!"{name}: path {path}, construction {a}, auxiliary {b}. Four mixed arm pairs and {2^(c.remaining.length+2)} hand assignments per pair."
end CyclicOximeJunctionFamily
