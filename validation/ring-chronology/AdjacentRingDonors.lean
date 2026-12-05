import TetraStereo.Engine.RingAlkeneAuxiliary
import TetraStereo.Engine.RingDonorFrameBasis
import TetraStereo.Engine.RingDonorTraversal
import TetraStereo.Engine.RingOccurrenceOrder
import Mathlib.Data.Fin.Rev

/-! Two equivalent saturated cycloalkyl ligands on one vinyl carbon. Each
attachment has a CHD neighbour in both ring directions. -/
namespace AdjacentRingDonors
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (Geometry readback?)

/-- Signed volumes use the written attachment order and the short-path
order at each CHD. A return through the other branch exchanges two rays. -/
structure Hands where
  attachment : RS
  first : RS
  second : RS
  deriving DecidableEq, Repr

inductive State where
  | equal (donor : RS)
  | pseudo (parent : PseudoRS)
  deriving DecidableEq, Repr

def Hands.state (h : Hands) : State :=
  if h.first == h.second then .equal h.first
  else .pseudo (if h.attachment == h.first then .r else .s)

/-- Signed result of the first deciding comparison between the whole rings. -/
def decision : State → State → RingRetainedStereoDecision.Result
  | .pseudo p,.pseudo q =>
    if p == q then ⟨none,0⟩ else ⟨some .lower,if p == .r then 1 else -1⟩
  | .pseudo _,.equal _ => ⟨some .unit,1⟩
  | .equal _,.pseudo _ => ⟨some .unit,-1⟩
  | .equal a,.equal b =>
    if a == b then ⟨none,0⟩ else ⟨some .fixedPair,if a == .R then 2 else -2⟩

def outcome (l r : State) (cis : Bool) : Option StereoOutcome := Id.run do
  let d := decision l r
  if d.score == 0 then return none
  let z := decide (d.score > 0) == cis
  if d.rule == some .fixedPair then return some (.enantiomorphicDoubleBond (if z then .seqCis else .seqTrans))
  return some (.alkene (if z then .Z else .E))

/-- Two fixed comparison partners distinguish all four classes on the
same face. In particular a change of written attachment hand cannot be
observed when the two short-path donor hands coincide. -/
theorem indistinguishable_iff (x y : Hands) :
    (∀ p : State, outcome x.state p true = outcome y.state p true) ↔ x.state = y.state := by
  constructor
  · intro all
    have a := all (.pseudo .r)
    have b := all (.equal .S)
    generalize x.state = u at *
    generalize y.state = v at *
    rcases u with ⟨_|_⟩ | ⟨_|_⟩ <;> rcases v with ⟨_|_⟩ | ⟨_|_⟩ <;> first | rfl | contradiction
  · rintro eqn p
    rw [eqn]

private def carbon (base i : Nat) := if i == 0 then base else base + 3*i-1
private def other (n : Nat) := 4+3*n-1
private def axis (n : Nat) : RingAlkeneAuxiliary.Frame := ⟨0,1,4,other n,2,3⟩

def graph (n : Nat) : RawMolecule := Id.run do
  let mut atoms := [.aliphatic .C,.aliphatic .C,.aliphatic .F,.aliphatic .H]
  let mut bonds : List RawBond := [⟨0,1,.double⟩,⟨1,2,.single⟩,⟨1,3,.single⟩]
  for base in [4,other n] do
    for i in List.range n do
      let v := carbon base i
      let m := i == 1 || i == n-1
      atoms := atoms ++ [.aliphatic .C,{AtomSpec.aliphatic .H with isotope? := if m then some 2 else none}]
      bonds := bonds ++ [⟨v,v+1,.single⟩]
      if i > 0 then
        atoms := atoms ++ [.aliphatic .H]
        bonds := bonds ++ [⟨v,v+2,.single⟩]
    bonds := bonds ++ [⟨0,base,.single⟩] ++ (List.range n).map fun i => ⟨carbon base i,carbon base ((i+1)%n),.single⟩
  return {atoms := atoms, bonds := bonds}

private structure FramePair where
  near : List Nat
  swapped : List Nat
  deriving DecidableEq

private def orders (n base : Nat) : FramePair × FramePair × FramePair :=
  let c := carbon base
  let a := c 1
  let b := c (n-1)
  let tip := fun v adjacent => (⟨[base,adjacent,v+1,v+2],[adjacent,base,v+1,v+2]⟩ : FramePair)
  (⟨[0,a,b,base+1],[0,b,a,base+1]⟩,tip a (c 2),tip b (c (n-2)))

private def rows (n base : Nat) (h : Hands) : List (List Nat × RS) :=
  let (p,a,b) := orders n base
  [(p.near,h.attachment),(p.swapped,h.attachment.swap),(a.near,h.first),(a.swapped,h.first.swap),
    (b.near,h.second),(b.swapped,h.second.swap)]

def Reads (n base : Nat) (g : Geometry) (h : Hands) : Prop :=
  let (p,a,b) := orders n base
  readback? g p.near = some h.attachment ∧ readback? g a.near = some h.first ∧ readback? g b.near = some h.second

private theorem rows_sound {n base g h} (ok : Reads n base g h) {o s} (mem : (o,s) ∈ rows n base h) :
    readback? g o = some s := by
  simp only [rows,orders,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok.1
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23,ok.1]; rfl
  · exact ok.2.1
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap12,ok.2.1]; rfl
  · exact ok.2.2
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap12,ok.2.2]; rfl

private def flip (h : Hands) : Hands := ⟨h.attachment.swap,h.first.swap,h.second.swap⟩
private def table (n : Nat) (l r : Hands) (rev : Bool) : RingAlkeneDonors.Hands := fun o =>
  let h := ((rows n 4 l ++ rows n (other n) r).lookup o)
  if rev then h.map RS.swap else h

private def code (n : Fin 8) : Hands :=
  let h := fun i => if n.val.testBit i then RS.S else RS.R
  ⟨h 0,h 1,h 2⟩

private theorem represented (h : Hands) : ∃ k, code k = h := by
  obtain ⟨a,b,c⟩ := h
  cases a <;> cases b <;> cases c <;> decide +kernel

def Certificate (n : Nat) (m : RawMolecule) (p : ForkTrees) : Prop :=
  frames m = [axis n] ∧ (∀ t, bondPlan? m [(axis n,t)] 0 1 = some (.coupled (axis n)
    (.donors (m.atomCount+2) p.left p.right) .ranked)) ∧
  ∀ i j : Fin 8, ∀ rev : Bool,
    let l := code i
    let r := code j
    RingAlkeneDonors.compareHands? (m.atomCount+2) p.left p.right (table n l r rev) =
      some (decision (if rev then (flip l).state else l.state) (if rev then (flip r).state else r.state))

instance (n : Nat) (m : RawMolecule) (p : ForkTrees) : Decidable (Certificate n m p) := by
  unfold Certificate
  infer_instance

theorem public_four_states (n : Nat) (m : RawMolecule) (p : ForkTrees) (cert : Certificate n m p)
    (g : SpatialConfiguration) (size : g.positions.length = m.atomCount) (l r : Hands) (cis : Bool)
    (left : Reads n 4 (fun i => g.positions[i]?) l) (right : Reads n (other n) (fun i => g.positions[i]?) r)
    (face : (axis n).measure (fun i => g.positions[i]?) = some cis) :
    stereoFromRaw? m g 0 1 = outcome l.state r.state cis := by
  obtain ⟨i,hi⟩ := represented l
  obtain ⟨j,hj⟩ := represented r
  have current := cert.2.2 i j false
  have mirror := cert.2.2 i j true
  simp only [hi,hj,Bool.false_eq_true,if_false] at current
  simp only [hi,hj,if_true] at mirror
  have realizes (o h) (hit : table n l r false o = some h) : readback? (fun v => g.positions[v]?) o = some h := by
    obtain ⟨pre,post,listed,_⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (o,h) ∈ rows n 4 l ++ rows n (other n) r := by rw [listed]; simp
    rcases List.mem_append.mp mem with a | b
    · exact rows_sound left a
    · exact rows_sound right b
  have eqn := stereoFromRaw_of_hands m g 0 1 (axis n) _ p.left p.right (table n l r false) _ _ cis size
    (by simp [cert.1,face,cert.2.1]) face realizes current mirror
  rw [eqn]
  obtain ⟨a,b,c⟩ := l
  obtain ⟨u,v,w⟩ := r
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> cases cis <;> rfl

private def leaf : RingAlkeneDonors.Tree := .node .absent .nil
private def between : Nat → RingAlkeneDonors.Tree → RingAlkeneDonors.Tree
  | 0,t => t
  | k+1,t => .node .absent (.ofList [(0,0,leaf),(0,0,leaf),(2,2,between k t)])

private def arm (n base : Nat) : RingAlkeneDonors.Tree :=
  let (_,a,b) := orders n base
  let donor := fun o t => RingAlkeneDonors.Tree.node (.fixed o) (.ofList [(1,1,leaf),(0,0,leaf),(2,2,t)])
  let walk := fun (first lastRay : FramePair) => donor first.near (between (n-3) (donor lastRay.swapped leaf))
  let rays := [⟨0,3,none⟩,⟨base+1,0,some 0⟩,⟨carbon base 1,1,some 1⟩,⟨carbon base (n-1),1,some 2⟩]
  .node (.dependent rays) (.ofList [(0,0,leaf),(1,1,walk a b),(1,1,walk b a)])

def pair (n : Nat) : ForkTrees := ⟨4,other n,arm n 4,arm n (other n)⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
theorem cyclopropyl_certificate : Certificate 3 (graph 3) (pair 3) := by
  constructor
  · decide +kernel
  constructor
  · rintro (_ | ⟨_ | _⟩) <;> decide +kernel
  · decide +kernel

/-- Deliberately exchange only the two ring walks, leaving the ray selectors stale. -/
private def staleSlots : RingAlkeneDonors.Tree → RingAlkeneDonors.Tree
  | .node s (.cons l k h (.cons a b x (.cons c d y .nil))) =>
    .node s (.cons l k h (.cons c d y (.cons a b x .nil)))
  | t => t

private def replayTraversal (n depth : Nat) (p : ForkTrees) : IO Unit := do
  let reverse : RingDonorTraversal.Schedule := fun _ _ => Fin.revPerm
  let keep : RingDonorTraversal.Schedule := fun _ _ => Equiv.refl _
  let x := RingDonorTraversal.present reverse reverse depth p.left
  let y := RingDonorTraversal.present reverse keep depth p.right
  let stale := staleSlots p.left
  let mut changed := 0
  for i in List.finRange 8 do
    for j in List.finRange 8 do
      for rev in [false,true] do
        let read := table n (code i) (code j) rev
        let expected := some (decision (if rev then (flip (code i)).state else (code i).state)
          (if rev then (flip (code j)).state else (code j).state))
        unless RingAlkeneDonors.compareHands? depth x y read == expected do
          throw (IO.userError s!"reindexing changed ring size {n}, hand pair {i},{j}, reflection {rev}")
        if RingAlkeneDonors.compareHands? depth stale p.right read != expected then
          changed := changed + 1
  unless changed > 0 do throw (IO.userError "stale-selector control failed to distinguish the orders")
  IO.println s!"Ring size {n}: 128 transported comparisons agree; stale slots change {changed}."

open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source
  RingAlkeneAuxiliary.saturatedTreesIn? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Rotate onto each dependent ring attachment under both copy choices. -/
private def attachmentRotations (m : RawMolecule) (n : Nat) : IO Unit := do
  let some tree := RingAlkeneAuxiliary.coreTree? m 0 [(0,1)] | throw (IO.userError "missing source tree")
  for chosen in [[],[(0,1)]] do
    let v := RingCoreCopies.project (RingCoreCopies.joins [(0,1)]) (RingCoreCopies.joins chosen) tree
    for attachment in [4,other n] do
      let [child] := (RingAlkeneAuxiliary.children v).filter (fun c =>
        !(RingAlkeneAuxiliary.source c).forcedLeaf && (RingAlkeneAuxiliary.source c).atom == attachment) |
        throw (IO.userError "ambiguous attachment")
      let moved := ((⟨v,none⟩ : RingDonorCentroid.Cursor).enter child).oriented
      let some old := RingOccurrenceOrder.recover? m (m.atomCount+3) (canonicalCenterRoot 0) moved |
        throw (IO.userError "missing chemical root")
      unless old == v && RingAlkeneAuxiliary.saturatedTreesIn? m 0 4 (other n) old == some (pair n) do
        throw (IO.userError s!"lost a physical child slot at attachment {attachment}")
  IO.println s!"Ring size {n}: both attachment roots under both copy choices recover exact donor slots."

def replay : IO Unit := do
  for n in [3,4,5,6,7,8] do
    let m := graph n
    unless saturatedRingTrees? m 0 1 == some (pair n) do
      throw (IO.userError s!"the physical ring walks at size {n} differ from the predicted hierarchy")
    unless RingOccurrenceOrder.centroidDonors? m 0 1 == some (pair n) do
      throw (IO.userError s!"centroid traversal changed the donor trees at ring size {n}")
    let frames := RingDonorFrameBasis.basis (m.atomCount+2) (pair n).left (pair n).right
    unless frames.length == 6 && frames.all (fun c => c.length == 4 && decide c.Nodup) do
      throw (IO.userError s!"the two rings at size {n} should have six distinct physical frames")
    unless decide (Certificate n m (pair n)) do
      throw (IO.userError s!"four-state certificate failed at ring size {n}")
    IO.println s!"Ring size {n}: centroid donor trees, public plan and all 64 hand pairs in both reflection states verified."
    attachmentRotations m n
    replayTraversal n (m.atomCount+2) (pair n)

end AdjacentRingDonors
assert_kernel_only AdjacentRingDonors.cyclopropyl_certificate
assert_kernel_only AdjacentRingDonors.indistinguishable_iff
assert_kernel_only AdjacentRingDonors.public_four_states

def main := AdjacentRingDonors.replay
