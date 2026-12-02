import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Spatial round trips and geometry laws on three independent constitutional
graphs. Geometric inputs are unranked four-ray pairings or frozen coordinates. -/
namespace AlkeneAuxiliaryWitness
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary

private structure Sample where
  name : String
  seed : Nat
  points : List (List Int)
  reader : List String
  deriving Lean.FromJson

private structure Family where
  family : String
  carbons : Nat
  bonds : List (List Nat)
  axes : List (List Nat)
  samples : List Sample
  deriving Lean.FromJson

private def data := include_str "random-rings/alkene-auxiliaries/cases.jsonl"
private abbrev Graph := Nat × Nat × List (Nat × Nat × Nat)

elab "auxGraph%" name:str : term => do
  for line in data.splitOn "\n" do
    unless line.isEmpty do
      match Lean.Json.parse line >>= Lean.fromJson? (α := Family) with
      | .error msg => throwError "{msg}"
      | .ok f => if f.family == name.getString then
          let some first := f.samples[0]? | throwError "no coordinate samples"
          let count := first.points.length
          unless f.carbons ≤ count && f.samples.all (fun s => s.points.length == count) &&
            f.bonds.all (fun b => b.length == 3 && b[0]! < count && b[1]! < count &&
              (b[2]! == 1 || b[2]! == 2)) do throwError "invalid molecular table"
          return Lean.toExpr ((f.carbons,count,f.bonds.map fun b => (b[0]!,b[1]!,b[2]!)) : Graph)
  throwError "unknown graph {name}"

private def molecule (g : Graph) : RawMolecule where
  atoms := List.replicate g.1 (.aliphatic .C) ++ List.replicate (g.2.1-g.1) (.aliphatic .H)
  bonds := g.2.2.map fun (p,q,k) => ⟨p,q,if k == 2 then .double else .single⟩

private def book := molecule (auxGraph% "bluebook")
private def joined := molecule (auxGraph% "joined")
private def fused := molecule (auxGraph% "fused")

private def A : RingAlkeneAuxiliary.Frame := ⟨0,4,1,3,5,12⟩
private def B : RingAlkeneAuxiliary.Frame := ⟨2,6,1,3,7,16⟩
private def J : RingAlkeneAuxiliary.Frame := ⟨0,10,2,6,11,32⟩
private def K : RingAlkeneAuxiliary.Frame := ⟨15,1,14,41,5,9⟩
private def U : RingAlkeneAuxiliary.Frame := ⟨5,6,4,24,7,25⟩
private def V : RingAlkeneAuxiliary.Frame := ⟨13,14,12,38,15,39⟩
private def W : RingAlkeneAuxiliary.Frame := ⟨0,1,2,10,9,17⟩

private def ez (v : Bool) : AlkeneEZ := if v then .Z else .E
private def label (m : RawMolecule) (bits : Readings) (f : RingAlkeneAuxiliary.Frame) :=
  (fromReadings? m bits f.p f.q).map Report.ez

private def both (m : RawMolecule) (f h : RingAlkeneAuxiliary.Frame) (x y : Bool) :=
  let bits := [(f,some x),(h,some y)]
  (label m bits f,label m bits h)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem book_bits (x y : Bool) : both book A B x y = (some (ez (x == y)),some (ez (x == y))) := by
  cases x <;> cases y <;> decide +kernel

private theorem physical_pair {m : RawMolecule} {f h : RingAlkeneAuxiliary.Frame} (g : SpatialConfiguration)
    (size : g.positions.length = m.atomCount) (fs : frames m = [f,h]) (x y : Bool)
    (left : f.measure (fun v => g.positions[v]?) = some x)
    (right : h.measure (fun v => g.positions[v]?) = some y)
    (result : both m f h x y = (some (ez (x == y)),some (ez (x == y)))) :
    ((fromRaw? m g f.p f.q).map Report.ez,(fromRaw? m g h.p h.q).map Report.ez) =
      (some (ez (x == y)),some (ez (x == y))) := by
  simpa [fromRaw?,size,fs,left,right,both,label] using result

theorem bluebook_all_coordinates (g : SpatialConfiguration) (size : g.positions.length = book.atomCount)
    (x y : Bool) (left : A.measure (fun v => g.positions[v]?) = some x)
    (right : B.measure (fun v => g.positions[v]?) = some y) :
    ((fromRaw? book g A.p A.q).map Report.ez,(fromRaw? book g B.p B.q).map Report.ez) =
      (some (ez (x == y)),some (ez (x == y))) :=
  physical_pair g size (by decide +kernel) x y left right (book_bits x y)

theorem joined_bits (x y : Bool) : both joined J K x y = (some (ez (x == y)),some (ez (x == y))) := by
  cases x <;> cases y <;> decide +kernel

/-- All four local pairings, on the actual three-bridge diene. Each formal
double bond lies on two cycles. The central priorities require Rule 3. -/
theorem bridged_all_coordinates (g : SpatialConfiguration) (size : g.positions.length = joined.atomCount)
    (x y : Bool) (left : J.measure (fun v => g.positions[v]?) = some x)
    (right : K.measure (fun v => g.positions[v]?) = some y) :
    ((fromRaw? joined g J.p J.q).map Report.ez,(fromRaw? joined g K.p K.q).map Report.ez) =
      (some (ez (x == y)),some (ez (x == y))) :=
  physical_pair g size (by decide +kernel) x y left right (joined_bits x y)

private def fusedReading (x y central : Bool) :=
  let bits := [(U,some x),(V,some y),(W,some central)]
  (fromReadings? fused bits W.p W.q).map fun r => (r.ez,r.left.senior,r.right.senior,
    r.left.rule3Sphere,r.right.rule3Sphere)

private def expectedFused (x y central : Bool) : Option (AlkeneEZ × Nat × Nat × Option Nat × Option Nat) :=
  if x == y then none else some (ez central,if x then 2 else 10,if x then 9 else 17,some 5,some 5)

/-- Both bridgeheads rank the physical path with the seqcis remote alkene
first. Equal remote configurations leave both paths tied. -/
theorem fused_bits (x y central : Bool) : fusedReading x y central = expectedFused x y central := by
  cases x <;> cases y <;> cases central <;> decide +kernel

theorem fused_all_coordinates (g : SpatialConfiguration) (size : g.positions.length = fused.atomCount)
    (x y c : Bool) (hx : U.measure (fun v => g.positions[v]?) = some x)
    (hy : V.measure (fun v => g.positions[v]?) = some y) (hc : W.measure (fun v => g.positions[v]?) = some c) :
    ((fromRaw? fused g W.p W.q).map fun r => (r.ez,r.left.senior,r.right.senior,
      r.left.rule3Sphere,r.right.rule3Sphere)) = expectedFused x y c := by
  have fs : frames fused = [U,V,W] := by decide +kernel
  simpa [fromRaw?,size,fs,hx,hy,hc,fusedReading] using fused_bits x y c

-- Missing geometry differs from a determinate seqtrans observation.
#guard fromReadings? book [(A,some false),(B,none)] A.p A.q == none
#guard fromReadings? fused [(U,none),(V,some false),(W,some true)] W.p W.q == none

private def geometry (s : Sample) : SpatialConfiguration :=
  ⟨s.points.map fun p => ⟨((p[0]! : Int) : ℚ),((p[1]! : Int) : ℚ),((p[2]! : Int) : ℚ)⟩⟩

/-- Replay each frozen coordinate set independently of the finite truth
tables. An unfamiliar family, missing axis or missing relative frame fails. -/
def replay : IO Unit := do
  let mut count := 0
  let mut positive := 0
  let mut tied := 0
  for line in data.splitOn "\n" do
    unless line.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Family))
      let m ← match f.family with
        | "bluebook" => pure book | "joined" => pure joined | "fused" => pure fused
        | other => throw (IO.userError s!"unknown family {other}")
      for s in f.samples do
        let g := geometry s
        let pos := fun v => g.positions[v]?
        let bonds := f.axes.map fun a => (fromRaw? m g a[0]! a[1]!)
        let stereo := f.axes.map fun a => stereoFromRaw? m g a[0]! a[1]!
        let ordinary := bonds.map fun r => r.map fun v =>
          StereoOutcome.alkene (if v.ez == .Z then .Z else .E)
        unless stereo == ordinary do throw (IO.userError s!"ordinary regression {s.name} {s.seed}")
        let localBits := (frames m).mapM fun fr => fr.measure pos
        let success : Bool := match f.family,localBits,bonds with
          | "bluebook",some [x,y],[some l,some r] =>
            l.ez == ez (x == y) && r.ez == l.ez && l.left.rule3Sphere == some 3 &&
              r.left.rule3Sphere == some 3 && (s.seed != 73202 || (r.ez == .E && r.left.senior == 1))
          | "joined",some [x,y],[some l,some r] =>
            l.ez == ez (x == y) && r.ez == l.ez && l.left.rule3Sphere == some 6 && r.left.rule3Sphere == some 6
          | "fused",some [x,y,c],[z,some l,some r] =>
            let observed := z.map fun b => (b.ez,b.left.senior,b.right.senior,b.left.rule3Sphere,b.right.rule3Sphere)
            let name := fun v : AlkeneEZ => if v == .Z then "Z" else "E"
            observed == expectedFused x y c && l.ez == ez x && r.ez == ez y &&
              s.reader == [(z.map fun b => name b.ez).getD "-",name l.ez,name r.ez]
          | _,_,_ => false
        unless success do throw (IO.userError s!"failed {s.name} {s.seed}")
        count := count + 1
        positive := positive + (bonds.filter Option.isSome).length
        tied := tied + (bonds.filter Option.isNone).length
  unless (count,positive,tied) == (36,84,12) do throw (IO.userError "incomplete panel")
  IO.println s!"{count} coordinate tables, {positive} assigned bonds, {tied} Rule 3 ties"

end AlkeneAuxiliaryWitness
assert_kernel_only AlkeneAuxiliaryWitness.bluebook_all_coordinates
assert_kernel_only AlkeneAuxiliaryWitness.bridged_all_coordinates
assert_kernel_only AlkeneAuxiliaryWitness.fused_all_coordinates

def main : IO Unit := AlkeneAuxiliaryWitness.replay
