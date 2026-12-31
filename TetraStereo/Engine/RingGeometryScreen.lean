import TetraStereo.KernelOnly

/-!
# Integer all-atom geometry checks for the strychnine conformer comparison

An edge occurs once, in either direction. Indices start at zero. A coordinate
unit is 10⁻⁶ Å. All bounds are inclusive and specific to this model. They
define an admissibility test, not universal steric or energetic criteria.
The graph has explicit H, with all hydrogens carbon-bound. The separate
valence check takes a list of the edges that carry a second bond.
-/

set_option autoImplicit false

namespace TetraStereo.Engine.RingGeometryScreen

inductive Element where
  | H | C | N | O
  deriving DecidableEq, BEq, Repr

abbrev Edge := Nat × Nat
abbrev Point := Int × Int × Int
abbrev Geometry := List Point

def everyPair {α : Type} (ok : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => rest.all (ok a) && everyPair ok rest

def neighbors (edges : List Edge) (i : Nat) : List Nat :=
  edges.filterMap fun e =>
    if e.1 == i then some e.2 else if e.2 == i then some e.1 else none

private def sameEdge (e f : Edge) : Bool :=
  (e.1 == f.1 && e.2 == f.2) || (e.1 == f.2 && e.2 == f.1)

private def bitMask (i : Nat) := Nat.shiftLeft 1 i

/-- Each pass through the undirected edges extends the reachable set by
at least one vertex unless the entire component of vertex 0 is marked. -/
private def connected (edges : List Edge) (goal : Nat) : Nat → Nat → Bool
  | 0, mask => mask == goal
  | fuel + 1, mask =>
    if mask == goal then true
    else
      let more := edges.foldl (fun seen e =>
        let ends := Nat.lor (bitMask e.1) (bitMask e.2)
        if Nat.land seen ends == 0 then seen else Nat.lor seen ends) mask
      connected edges goal fuel more

private def degreeOK : Element → Nat → Bool
  | .H, n => n == 1
  | .C, n => n == 3 || n == 4
  | .N, n => n == 3
  | .O, n => n == 1 || n == 2

def graphOK (atoms : List Element) (edges : List Edge) : Bool :=
  let n := atoms.length
  n != 0 &&
  edges.all (fun e => e.1 != e.2 && decide (e.1 < n) && decide (e.2 < n)) &&
  everyPair (fun e f => !(sameEdge e f)) edges &&
  atoms.zipIdx.all (fun a => degreeOK a.1 (neighbors edges a.2).length) &&
  connected edges (bitMask n - 1) n 1

/-- A check specialized to the explicit hydrogen strychnine graph. -/
def formulaOK (atoms : List Element) (edges : List Edge) : Bool :=
  let count := fun (el : Element) (degree : Nat) =>
    atoms.zipIdx.countP (fun a => a.1 == el && (neighbors edges a.2).length == degree)
  atoms.length == 47 && edges.length == 53 &&
  count .C 4 == 12 && count .C 3 == 9 && count .N 3 == 2 &&
  count .O 2 == 1 && count .O 1 == 1 && count .H 1 == 22

private def valence : Element → Nat
  | .H => 1
  | .C => 4
  | .N => 3
  | .O => 2

/-- A supplied Kekulé assignment must place extra orders only on distinct
edges and give every atom its neutral valence. Use with `graphOK`. -/
def valenceOK (atoms : List Element) (edges doubles : List Edge) : Bool :=
  doubles.all (fun e => edges.any (sameEdge e)) &&
  everyPair (fun e f => !(sameEdge e f)) doubles &&
  atoms.zipIdx.all fun a =>
    (neighbors edges a.2).length + (neighbors doubles a.2).length == valence a.1

private def sq (x : Int) : Nat := x.natAbs * x.natAbs

def dist2 (p q : Point) : Nat :=
  sq (p.1 - q.1) + sq (p.2.1 - q.2.1) + sq (p.2.2 - q.2.2)

private def bondRange : Element → Element → Nat × Nat
  | .C, .H | .H, .C => (1070000, 1130000)
  | .C, .C => (1320000, 1580000)
  | .C, .N | .N, .C => (1350000, 1510000)
  | .C, .O | .O, .C => (1200000, 1450000)
  | _, _ => (1, 0)

def bondsOK (atoms : List Element) (edges : List Edge) (xyz : Geometry) : Bool :=
  edges.all fun e =>
    let r := bondRange (atoms.getD e.1 .H) (atoms.getD e.2 .H)
    let d := dist2 (xyz.getD e.1 (0,0,0)) (xyz.getD e.2 (0,0,0))
    decide (r.1 * r.1 ≤ d) && decide (d ≤ r.2 * r.2)

/-- Integer bounds on −100 cos θ. The dot product must be negative before
the squared comparisons are used. -/
private def angleRange : Element → Nat → Nat × Nat
  | .C, 4 => (15, 52)
  | .C, 3 => (30, 67)
  | .N, 3 => (25, 64)
  | .O, 2 => (38, 53)
  | _, _ => (1, 0)

def angleOK (r : Nat × Nat) (c p q : Point) : Bool :=
  let t := (p.1 - c.1) * (q.1 - c.1) +
    (p.2.1 - c.2.1) * (q.2.1 - c.2.1) +
    (p.2.2 - c.2.2) * (q.2.2 - c.2.2)
  let u := dist2 c p * dist2 c q
  let v := 10000 * sq t
  decide (t < 0) && decide (r.1 * r.1 * u ≤ v) && decide (v ≤ r.2 * r.2 * u)

def anglesOK (atoms : List Element) (edges : List Edge) (xyz : Geometry) : Bool :=
  atoms.zipIdx.all fun a =>
    let ns := neighbors edges a.2
    everyPair (angleOK (angleRange a.1 ns.length) (xyz.getD a.2 (0,0,0)))
      (ns.map fun i => xyz.getD i (0,0,0))

/-- First minimum for pairs three edges apart, second for four or more. -/
private def stericFloors : Element → Element → Nat × Nat
  | .H, .H => (2000000, 2000000)
  | .C, .H | .H, .C => (2450000, 2600000)
  | .C, .N | .N, .C => (2800000, 3200000)
  | .C, .O | .O, .C => (2800000, 2900000)
  | .C, .C => (2600000, 3150000)
  | .H, .O | .O, .H => (2200000, 2300000)
  | .H, .N | .N, .H => (2400000, 2750000)
  | _, _ => (3200000, 3200000)

private structure Site where
  i : Nat
  el : Element
  p : Point
  ns : List Nat

/-- A pair clearing the larger floor needs no graph search. Otherwise a
bond or shared neighbor exempts it. The smaller floor applies only with
an explicit three-edge path between the endpoints. -/
private def pairOK (edges : List Edge) (a b : Site) : Bool :=
  let r := stericFloors a.el b.el
  let d := dist2 a.p b.p
  decide (r.2 * r.2 ≤ d) ||
  a.ns.contains b.i || a.ns.any (fun k => b.ns.contains k) ||
  (decide (r.1 * r.1 ≤ d) &&
    a.ns.any (fun j => (neighbors edges j).any fun k => b.ns.contains k))

def stericsOK (atoms : List Element) (edges : List Edge) (xyz : Geometry) : Bool :=
  everyPair (pairOK edges) (atoms.zipIdx.map fun a =>
    ⟨a.2, a.1, xyz.getD a.2 (0,0,0), neighbors edges a.2⟩)

/-- Check lengths and graph support before looking up any coordinate. -/
def admitted (atoms : List Element) (edges : List Edge) (xyz : Geometry) : Bool :=
  atoms.length == xyz.length && graphOK atoms edges &&
  bondsOK atoms edges xyz && anglesOK atoms edges xyz && stericsOK atoms edges xyz

end TetraStereo.Engine.RingGeometryScreen
