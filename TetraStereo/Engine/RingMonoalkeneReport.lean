import TetraStereo.Engine.RingHydrogenReport
import TetraStereo.Engine.RingPairedAxis
import TetraStereo.Engine.RingAxisCut
import TetraStereo.Engine.RingCyclicPendant
import TetraStereo.OneCenter.CanonicalRule1bRepresentedProfileFidelity
import TetraStereo.OneCenter.AuthoritativeSemanticOrdinaryDoubleBondSpatialAssignment

/-! Atom and exocyclic bond reports on fully written neutral C/H graphs with one C=C.
Exterior ligand comparisons use the complete constitutional keys. Symmetric ring
termini use occurrence-specific auxiliary frames and the measured alkene geometry. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingMonoalkeneReport
open OneCenter
open RawMolecule (CanonicalBranchKey)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)

def supported (m : RawMolecule) : Bool :=
  m.stereochemicalAdmissible? &&
    m.bonds.countP (fun b => b.kind == .double) == 1 &&
    m.bonds.all (fun b => b.kind == .single || b.kind == .double) &&
    m.atoms.zipIdx.all fun (a,n) =>
      a.charge == 0 && !a.aromatic && a.isotope?.isNone && a.explicitHydrogens == 0 &&
        ((a.element == .C && m.incidentBondOrderSum n == 4) ||
         (a.element == .H && m.incidentBondOrderSum n == 1))

/-- Each arm starts at its physical neighbour. A truncated key cannot certify an order. -/
def key? (m : RawMolecule) (root ligand : Nat) : Option CanonicalBranchKey := do
  let k ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
    (m.atomCount + 1) (RawMolecule.canonicalRoot root ligand)
  guard k.complete
  return k

def priority? (m : RawMolecule) (root : Nat) : Option (List Nat) := do
  let neighbors := m.writtenNeighbors root
  guard (neighbors.length == 4)
  let keyed ← neighbors.mapM fun a => (key? m root a).map (a, ·)
  let ranked := keyed.insertionSort fun a b => RawMolecule.compareCanonicalBranchKeys a.2 b.2 ≠ .lt
  guard (ranked.Pairwise fun a b => RawMolecule.compareCanonicalBranchKeys a.2 b.2 = .gt)
  return ranked.map Prod.fst

private theorem keyed_atoms (m : RawMolecule) (root : Nat) (ns : List Nat)
    (keyed : List (Nat × CanonicalBranchKey))
    (built : ns.mapM (fun a => (key? m root a).map (a, ·)) = some keyed) :
    keyed.map Prod.fst = ns := by
  induction ns generalizing keyed with
  | nil => simpa using congrArg (Option.map (List.map Prod.fst)) built.symm
  | cons a ns ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, pure, Option.some.injEq] at built
    obtain ⟨_,⟨k,_,rfl⟩,rest,hr,rfl⟩ := built
    simp [ih rest hr]

/-- Every successful order contains all four neighbours. Each of its six pairwise
comparisons is strict on complete keys compiled from those very neighbours. -/
theorem priority_sound {m : RawMolecule} {root : Nat} {order : List Nat}
    (got : priority? m root = some order) :
    order.length = 4 ∧ order.Perm (m.writtenNeighbors root) ∧
      order.Pairwise (fun a b => ∃ ka kb, key? m root a = some ka ∧
        key? m root b = some kb ∧ RawMolecule.compareCanonicalBranchKeys ka kb = .gt) := by
  unfold priority? at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at got
  obtain ⟨_,width,keyed,built,_,strict,result⟩ := got
  simp [guard] at width
  simp [guard] at strict
  cases result
  have ranked := keyed.perm_insertionSort
    (fun a b => RawMolecule.compareCanonicalBranchKeys a.2 b.2 ≠ .lt)
  have members : ∀ p ∈ keyed, key? m root p.1 = some p.2 := by
    intro p hp
    obtain ⟨a,_,ha⟩ := RingRetainedUnitPass.forOutput built hp
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact hk
  have perm := (ranked.map Prod.fst).trans (List.Perm.of_eq (keyed_atoms m root _ _ built))
  refine ⟨perm.length_eq.trans width,perm,?_⟩
  rw [List.pairwise_map]
  exact strict.imp_of_mem fun ha hb h =>
    ⟨_,_,members _ (ranked.mem_iff.mp ha),members _ (ranked.mem_iff.mp hb),h⟩

/-- This endpoint reports tetrahedral atom labels. A constitutional tie requiring
stereo rules makes the request undetermined. Two ordinary terminal H atoms force
a completed refusal on every geometry in this domain. -/
def row? (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) :
    Option (Nat × Option RingNestedActivePair.Labels) := do
  let a ← m.atoms[root]?
  let ns := m.writtenNeighbors root
  if a.element != .C || ns.length != 4 ||
      2 ≤ ns.countP (fun n => m.atomZAt n == 1) then
    return (root,none)
  else
    let order ← priority? m root
    let hand ← readback? (fun n => g.positions[n]?) order
    return (root,some (.chiral hand,.chiral hand.swap))

/-- A published assignment has four molecular neighbours in strict priority
order. Both reported letters are the coordinate readbacks in that same order. -/
theorem assigned_certificate {m : RawMolecule} {g : SpatialConfiguration} {root : Nat}
    {pair : RingNestedActivePair.Labels} (assigned : row? m g root = some (root,some pair)) :
    ∃ order hand, order.Perm (m.writtenNeighbors root) ∧ order.length = 4 ∧
      order.Pairwise (fun a b => ∃ ka kb, key? m root a = some ka ∧
        key? m root b = some kb ∧ RawMolecule.compareCanonicalBranchKeys ka kb = .gt) ∧
      readback? (fun n => g.positions[n]?) order = some hand ∧
      readback? (mirror (fun n => g.positions[n]?)) order = some hand.swap ∧
      pair = (.chiral hand,.chiral hand.swap) := by
  unfold row? at assigned
  cases found : m.atoms[root]? with
  | none => simp [found] at assigned
  | some a =>
    simp only [found,Option.bind_eq_bind,Option.bind_some] at assigned
    split at assigned
    · cases assigned
    · obtain ⟨order,priority,rest⟩ := Option.bind_eq_some_iff.mp assigned
      obtain ⟨hand,volume,result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨width,perm,strict⟩ := priority_sound priority
      cases result
      exact ⟨order,hand,perm,width,strict,volume,by rw [LocalizedGenericMarkedRecalculation.readback_mirror,volume]; rfl,rfl⟩

/-- On a successfully read atom, exactly these structural tests produce a
completed tetrahedral refusal. The caller checks ordinary isotopes and valence
in `supported` before interpreting the hydrogen count. -/
theorem refusal_iff {m : RawMolecule} {g : SpatialConfiguration} {root : Nat}
    {a : AtomSpec} (found : m.atoms[root]? = some a) :
    row? m g root = some (root,none) ↔
      a.element ≠ .C ∨ (m.writtenNeighbors root).length ≠ 4 ∨
        2 ≤ (m.writtenNeighbors root).countP (fun n => m.atomZAt n == 1) := by
  unfold row?
  simp only [found,Option.bind_eq_bind,Option.bind_some]
  split
  · rename_i yes
    simpa [or_assoc] using yes
  · rename_i no
    have outside : ¬ (a.element ≠ .C ∨ (m.writtenNeighbors root).length ≠ 4 ∨
        2 ≤ (m.writtenNeighbors root).countP (fun n => m.atomZAt n == 1)) := by simpa [and_assoc] using no
    simp [Option.bind_eq_some_iff,outside]

namespace Exocyclic

private def carbons (m : RawMolecule) (n : Nat) :=
  (m.writtenNeighbors n).filter fun a => m.atomZAt a == 6

private def hydrogens (m : RawMolecule) (n : Nat) :=
  (m.writtenNeighbors n).filter fun a => m.atomZAt a == 1

/-- Trace one unbranched methylene chain from an alkene carbon. Keep both
physical ends of the chain for the alkene and tetrahedral coordinate readings. -/
private def trace? (m : RawMolecule) : Nat → Nat → Nat → Option (List Nat × Nat)
  | 0, _, _ => none
  | fuel+1, prev, n => do
    if (hydrogens m n).length != 2 then return ([],n)
    let [next] := (carbons m n).erase prev | none
    let (rest,stop) ← trace? m fuel n next
    return (n::rest,stop)

/-- A path expressed in terms of the written molecular neighbours. Each
interior has two hydrogens and exactly one forward carbon after the incoming
carbon is removed. The terminal atom is the first non-methylene. -/
inductive MethyleneSegment (m : RawMolecule) : Nat → Nat → List Nat → Nat → Prop
  | stop (prev n : Nat) (terminal : (hydrogens m n).length ≠ 2) :
      MethyleneSegment m prev n [] n
  | step {prev n next last : Nat} {rest : List Nat}
      (two : (hydrogens m n).length = 2)
      (forward : (carbons m n).erase prev = [next])
      (tail : MethyleneSegment m n next rest last) :
      MethyleneSegment m prev n (n::rest) last

private theorem trace_segment (m : RawMolecule) (fuel prev n : Nat)
    (path : List Nat) (last : Nat) (found : trace? m fuel prev n = some (path,last)) :
    MethyleneSegment m prev n path last := by
  induction fuel generalizing prev n path last with
  | zero => cases found
  | succ fuel ih =>
    by_cases two : (hydrogens m n).length = 2
    · simp only [trace?,two] at found
      cases fw : (carbons m n).erase prev with
      | nil => simp [fw] at found
      | cons c cs =>
        cases cs with
        | cons d ds => simp [fw] at found
        | nil =>
          cases h : trace? m fuel n c with
          | none => simp [fw,h] at found
          | some res =>
            obtain ⟨xs,t⟩ := res
            simp [fw,h] at found
            obtain ⟨rfl,rfl⟩ := found
            exact .step two fw (ih _ _ _ _ h)
    · simp [trace?,two] at found
      obtain ⟨rfl,rfl⟩ := found
      exact .stop _ _ two

/-- Count the carbons in a straight terminal alkyl group. A cycle exhausts
the traversal fuel and a branch fails the methylene or terminal methyl check. -/
private def alkylLength? (m : RawMolecule) (prev n : Nat) : Option Nat := do
  let (path,last) ← trace? m m.atomCount prev n
  guard ((hydrogens m last).length == 3)
  return path.length + 1

/-- Successive sorted atomic-number triples along a methylene segment,
including the children of its terminal carbon. -/
def chainProfile (methylenes : Nat) (terminal : List Nat) : List (List Nat) :=
  List.replicate methylenes [6,1,1] ++ [terminal]

/-- Rule 1a at the auxiliary occurrence. After the shared CH₂ prefix,
the terminal methyl has three H children and the ring-closure duplicate has
three phantom children. A pendant alkyl containing t+1 carbons outranks
the returning arm with k methylenes exactly when k < t+1. -/
theorem chain_priority (t k : Nat) :
    compare (chainProfile t [1,1,1]) (chainProfile k [0,0,0]) =
      (if k < t + 1 then .gt else .lt) := by
  induction t generalizing k with
  | zero => cases k <;> rfl
  | succ t ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change compare (chainProfile t [1,1,1]) (chainProfile k [0,0,0]) = _
      simpa using ih k

/-- Length criterion for the straight-chain special case. -/
def tailPriority? (m : RawMolecule) (prev n k : Nat) : Option Bool := do
  let length ← alkylLength? m prev n
  return decide (k < length)

/-- Every successful tail comparison witnesses a path in the input molecule,
ending at a written methyl. Its atomic-number profile gives the reported
order against a returning arm of k methylenes. -/
theorem tail_priority_witness {m : RawMolecule} {prev n k : Nat} {above : Bool}
    (found : tailPriority? m prev n k = some above) :
    ∃ path last, MethyleneSegment m prev n path last ∧ (hydrogens m last).length = 3 ∧
      compare (chainProfile path.length [1,1,1]) (chainProfile k [0,0,0]) =
        (if above then .gt else .lt) := by
  cases h : trace? m m.atomCount prev n with
  | none => simp [tailPriority?,alkylLength?,h] at found
  | some res =>
    obtain ⟨path,last⟩ := res
    by_cases methyl : (hydrogens m last).length = 3
    · simp [tailPriority?,alkylLength?,h,methyl] at found
      subst above
      exact ⟨path,last,trace_segment _ _ _ _ _ _ h,methyl,by simp [chain_priority]⟩
    · simp [tailPriority?,alkylLength?,h,methyl] at found

/-- Rooted saturated carbon trees with a repeated outgoing ligand at every
tetrahedron. The three-child constructor records the repeated child first.
This representation preserves multiplicity and does not depend on atom IDs. -/
inductive AlkylShape where
  | methyl
  | methylene (child : AlkylShape)
  | methine (twins : AlkylShape)
  | quaternary (twins other : AlkylShape)
  deriving DecidableEq, BEq, Repr

private def AlkylShape.fromChildren? : List AlkylShape → Option AlkylShape
  | [] => some .methyl
  | [a] => some (.methylene a)
  | [a,b] => if a = b then some (.methine a) else none
  | [a,b,c] => if a = b then some (.quaternary a c)
    else if b = c then some (.quaternary b a)
    else if c = a then some (.quaternary a b) else none
  | _ => none

private def readAlkyl? {α : Type} (node : List α → Option α) (m : RawMolecule) :
    Nat → List Nat → Nat → Nat → Option α
  | 0, _, _, _ => none
  | fuel+1, seen, prev, n => do
    guard (m.atomZAt n == 6 && !seen.contains n && (m.writtenNeighbors n).length == 4)
    let cs := (carbons m n).erase prev
    let children ← cs.mapM (readAlkyl? node m fuel (n::seen) n)
    node children

private abbrev alkylShape? := readAlkyl? AlkylShape.fromChildren?

/-- Child multiplicities, independent of the ordering of the input bonds. -/
def AlkylShape.Children : AlkylShape → List AlkylShape → Prop
  | .methyl, cs => cs = []
  | .methylene a, cs => cs = [a]
  | .methine a, cs => cs = [a,a]
  | .quaternary a b, cs => cs = [a,a,b] ∨ cs = [a,b,a] ∨ cs = [b,a,a]

private theorem children_exact (cs : List AlkylShape) (shape : AlkylShape) :
    AlkylShape.fromChildren? cs = some shape ↔ shape.Children cs := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,rest⟩⟩⟩⟩ <;> cases shape <;>
    simp [AlkylShape.fromChildren?,AlkylShape.Children] <;> (try split_ifs) <;> (try simp_all) <;> grind

/-- Finite rooted tree represented by the input bonds. The children of each
visited carbon must have the indicated shapes, including repeated copies.
Revisiting an ancestor or visiting an unsaturated carbon invalidates a witness. -/
def AlkylShape.Realizes (m : RawMolecule) : Nat → List Nat → Nat → Nat → AlkylShape → Prop
  | 0, _, _, _, _ => False
  | fuel+1, seen, prev, n, shape =>
    m.atomZAt n = 6 ∧ n ∉ seen ∧ (m.writtenNeighbors n).length = 4 ∧
    ∃ cs, List.Forall₂ (AlkylShape.Realizes m fuel (n::seen) n)
      ((carbons m n).erase prev) cs ∧ shape.Children cs

private theorem map_shapes {f : Nat → Option AlkylShape} {P : Nat → AlkylShape → Prop}
    (exactly : ∀ n s, f n = some s ↔ P n s) (ns : List Nat) (ss : List AlkylShape) :
    ns.mapM f = some ss ↔ List.Forall₂ P ns ss := by
  induction ns generalizing ss with
  | nil => cases ss <;> simp
  | cons n ns ih =>
    cases ss with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons s ss => simp [List.mapM_cons,Option.bind_eq_some_iff,exactly,ih]

/-- The executable recognizer accepts exactly the molecular witnesses for the
given rooted tree, at arbitrary depth and with any order of sibling bonds. -/
theorem alkylShape_exact (m : RawMolecule) (fuel : Nat) (seen : List Nat)
    (prev n : Nat) (shape : AlkylShape) :
    alkylShape? m fuel seen prev n = some shape ↔ AlkylShape.Realizes m fuel seen prev n shape := by
  induction fuel generalizing seen prev n shape with
  | zero => simp [alkylShape?,readAlkyl?,AlkylShape.Realizes]
  | succ fuel ih =>
    simp only [alkylShape?,readAlkyl?,AlkylShape.Realizes,Option.bind_eq_bind,Option.bind_eq_some_iff]
    simp [guard,children_exact,map_shapes (ih (n::seen) n),and_assoc]

private def AlkylShape.childNumbers : AlkylShape → List Nat
  | .methyl => [1,1,1]
  | .methylene _ => [6,1,1]
  | .methine _ => [6,6,1]
  | .quaternary .. => [6,6,6]

/-- First non-methylene carbon and its next sphere. At a quaternary carbon all
three first-sphere carbons tie, so their child triples are ranked as blocks. -/
def AlkylShape.profile : AlkylShape → Nat × List Nat × List Nat
  | .methylene a => let (t,z,w) := a.profile; (t+1,z,w)
  | .methyl => (0,[1,1,1],[])
  | .methine _ => (0,[6,6,1],[])
  | .quaternary a b =>
    let x := a.childNumbers
    let y := b.childNumbers
    (0,[6,6,6],if x < y then y ++ x ++ x else x ++ x ++ y)

inductive ArmView where
  | closure | bond | remote
  deriving DecidableEq, Repr

/-- At the C=C endpoint the return duplicate carries phantom children. A
bond-rooted incoming direction retains the other arm and a duplicate carbon.
In the opposite-centre digraph the real partner carbon is also present. Its
three carbon children precede the other arm's C,H,H and the duplicate's zeros. -/
def ArmView.layers : ArmView → List Nat × List Nat
  | .closure => ([0,0,0],[])
  | .bond => ([6,6,0],[])
  | .remote => ([6,6,6],[6,6,6,6,1,1,0,0,0])

def armOrder (t k : Nat) (z w : List Nat) (v : ArmView) : Ordering :=
  if t < k then compare z [6,1,1]
  else if k < t then compare [6,1,1] v.layers.1
  else (compare z v.layers.1).then (compare w v.layers.2)

private theorem AlkylShape.no_zero (a : AlkylShape) : 0 ∉ a.childNumbers := by
  cases a <;> simp [AlkylShape.childNumbers]

private theorem AlkylShape.profile_tip (a : AlkylShape) :
    (a.profile.2.1 = [1,1,1] ∨ a.profile.2.1 = [6,6,1] ∨ a.profile.2.1 = [6,6,6]) ∧
    0 ∉ a.profile.2.2 := by
  induction a with
  | methyl => decide
  | methine a ih => simp [AlkylShape.profile]
  | methylene a ih => simpa [AlkylShape.profile] using ih
  | quaternary a b ha hb =>
    simp only [AlkylShape.profile]
    split <;> simp [a.no_zero,b.no_zero]

private theorem strict_head (u v : List Nat) (us vs : List (List Nat)) (ne : u ≠ v) :
    compare (u::us) (v::vs) = compare u v := by
  change List.compareLex compare (u::us) (v::vs) = _
  rw [List.compareLex_cons_cons]
  cases h : compare u v with
  | eq => exact (ne (Std.compare_eq_eq_iff_eq.mp h)).elim
  | lt => rfl
  | gt => rfl

theorem window_order (t k : Nat) (z w : List Nat) (v : ArmView)
    (tip : z = [1,1,1] ∨ z = [6,6,1] ∨ z = [6,6,6]) (positive : 0 ∉ w)
    (tailRest armRest : List (List Nat)) :
    compare (List.replicate t [6,1,1] ++ z::w::tailRest)
      (List.replicate k [6,1,1] ++ v.layers.1::v.layers.2::armRest) =
      armOrder t k z w v := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero =>
      rcases tip with rfl | rfl | rfl <;> cases v <;> try rfl
      change compare (w::tailRest) ([6,6,6,6,1,1,0,0,0]::armRest) = _
      apply strict_head
      intro eqn
      apply positive
      rw [eqn]
      decide
    | succ k => rcases tip with rfl | rfl | rfl <;> rfl
  | succ t ih =>
    cases k with
    | zero => cases v <;> rfl
    | succ k =>
      change compare (List.replicate t [6,1,1] ++ z::w::tailRest)
        (List.replicate k [6,1,1] ++ v.layers.1::v.layers.2::armRest) = _
      simpa only [armOrder,Nat.succ_lt_succ_iff] using ih k

/-- For every supported tree, ring arm length and choice of root, the
computed comparison agrees with lexicographic Rule 1a for *all* continuations
below the displayed spheres. A deeper branch cannot reverse the decision. -/
theorem alkyl_window_complete (shape : AlkylShape) (k : Nat) (v : ArmView)
    (tailRest armRest : List (List Nat)) :
    let (t,z,w) := shape.profile
    compare (List.replicate t [6,1,1] ++ z::w::tailRest)
      (List.replicate k [6,1,1] ++ v.layers.1::v.layers.2::armRest) = armOrder t k z w v :=
  window_order _ _ _ _ _ shape.profile_tip.1 shape.profile_tip.2 _ _

/-- Only a pendant between the two ring directions introduces an odd
permutation. Passing both changes the tetrahedral order by a three-cycle. -/
def profileFlips (t k : Nat) (z w : List Nat) : Bool × Bool :=
  let above := fun v => armOrder t k z w v == .gt
  (xor (above .closure) (above .bond), xor (above .closure) (above .remote))

def AlkylShape.flips (shape : AlkylShape) (k : Nat) : Bool × Bool :=
  let (t,z,w) := shape.profile
  profileFlips t k z w

private def repeatedAlkyl (m : RawMolecule) (n : Nat) : Bool := Id.run do
  if (m.writtenNeighbors n).length != 4 || (hydrogens m n).length ≥ 2 then return false
  let shapes := (carbons m n).filterMap (alkylShape? m m.atomCount [n] n)
  return !decide shapes.Nodup

structure RingFace where
  center : Nat
  nearA : Nat
  nearB : Nat
  armA : Nat
  armB : Nat
  alkyl : Nat
  hydrogen : Nat
  longTail : Bool := false
  /-- Re-rooting at the opposite ring centre changes the auxiliary ordering. -/
  contextDiff : Bool := false
  deriving Repr

/-- Discover an even ring with a CH(alkyl) opposite the exocyclic double
bond. The two disjoint paths have equal length and exclusively CH₂ interiors. -/
private def faceSkeleton? (m : RawMolecule) (head partner : Nat) : Option (RingFace × Nat) := do
  let [a,b] := (carbons m head).erase partner | none
  let (pa,stop) ← trace? m m.atomCount head a
  let (pb,stop') ← trace? m m.atomCount head b
  guard (stop == stop' && 1 ≤ pa.length && pa.length == pb.length)
  guard (([head,partner,stop] ++ pa ++ pb).Nodup)
  let x ← pa.getLast?
  let y ← pb.getLast?
  let [sub] := ((carbons m stop).erase x).erase y | none
  let [h] := hydrogens m stop | none
  return (⟨stop,a,b,x,y,sub,h,false,false⟩,pa.length)

def face? (m : RawMolecule) (head partner : Nat) : Option RingFace := do
  let (face,k) ← faceSkeleton? m head partner
  let shape ← alkylShape? m m.atomCount [face.center] face.center face.alkyl
  let (bond,remote) := shape.flips k
  return {face with longTail := bond, contextDiff := xor bond remote}

/-- Choose which *alkene* ligand leads to an R auxiliary occurrence at the
opposite CH. Entering the other arm exchanges its two ring directions. -/
def RingFace.rReference? (f : RingFace) (g : Geometry) : Option (Nat × Nat) := do
  let h ← readback? g [f.armA,f.armB,f.alkyl,f.hydrogen]
  return if h == .R then (f.nearA,f.nearB) else (f.nearB,f.nearA)

private def aligned (xs xt ys yt : ℚ) : Bool :=
  0 < xs && xt < 0 && ys < 0 && 0 < yt

private def pairing? (xs xt ys yt : ℚ) : Option Bool :=
  let a := aligned xs xt ys yt
  let b := aligned xt xs yt ys
  if a == b then none else some a

private def side? (g : Geometry) (head partner near far : Nat) : Option ℚ := do
  let [p,q,x,y] ← [head,partner,near,far].mapM g | none
  return CartesianPoint3.rule3SideProduct p q x y

private def readPair? (xs xt ys yt : Option ℚ) : Option Bool := do
  pairing? (← xs) (← xt) (← ys) (← yt)

/-- Choose the near ligand on the same side as the far senior reference.
All four projected side products must agree on one pairing. -/
def cisArm? (g : Geometry) (head partner a b senior junior : Nat) : Option Bool :=
  let side := side? g head partner
  readPair? (side a senior) (side a junior) (side b senior) (side b junior)

/-- Two exterior ligands belong to one ring through the endpoint exactly when
there is a return path avoiding the endpoint. The cut excludes endocyclic axes. -/
private def onRing (m : RawMolecule) (p q : Nat) : Bool := Id.run do
  let [a,b] := (m.writtenNeighbors p).erase q | return false
  return (m.reachableAvoiding (m.atomCount + 1) p [a] [a]).contains b

def exocyclicAxis (m : RawMolecule) (p q : Nat) : Bool :=
  (onRing m p q || onRing m q p) && (RingAxisCut.partition? m p q).isSome

/-- Rank both physical neighbours remaining after removal of the axis partner.
The complete keys include every closure occurrence at its actual root distance. -/
def strictReferences? (m : RawMolecule) (p q : Nat) : Option (Nat × Nat) := do
  let [a,b] := (m.writtenNeighbors p).erase q | none
  let ka ← key? m p a
  let kb ← key? m p b
  if RawMolecule.compareCanonicalBranchKeys ka kb == .gt then return (a,b)
  if RawMolecule.compareCanonicalBranchKeys kb ka == .gt then return (b,a)
  none

/-- A successful order consists of the two exterior atoms, with a witnessed
strict comparison in the returned direction. -/
theorem strictReferences_sound {m : RawMolecule} {p q a b : Nat}
    (ok : strictReferences? m p q = some (a,b)) :
    ([a,b].Perm ((m.writtenNeighbors p).erase q)) ∧
      ∃ ka kb, key? m p a = some ka ∧ key? m p b = some kb ∧
        RawMolecule.compareCanonicalBranchKeys ka kb = .gt := by
  unfold strictReferences? at ok
  split at ok <;> try contradiction
  rename_i x y ns
  rw [ns]
  cases hx : key? m p x with
  | none => simp [hx] at ok
  | some kx =>
    cases hy : key? m p y with
    | none => simp [hx,hy] at ok
    | some ky =>
      simp only [hx,hy,Option.bind_some,Option.bind_eq_bind] at ok
      split at ok
      · rename_i high
        cases ok
        exact ⟨List.Perm.refl _,kx,ky,hx,hy,by simpa using high⟩
      · split at ok <;> try contradiction
        rename_i high
        cases ok
        exact ⟨List.Perm.swap ..,ky,kx,hy,hx,by simpa using high⟩

/-- Read a simple unsubstituted ring returning to the same atom through a
different neighbour. Reversing this chain exchanges only CH₂ groups. -/
private def returnsByMethylene (m : RawMolecule) (p a b : Nat) : Bool := Id.run do
  let some (path,last) := trace? m m.atomCount p a | return false
  return last == p && a != b && path.Nodup && path.getLast? == some b

private def plainRingAt (m : RawMolecule) (p : Nat) : Bool :=
  let cs := carbons m p
  cs.any fun a => cs.any fun b => returnsByMethylene m p a b

/-- Matching admitted alkyl trees carry no internal stereocentre. Each
successful comparison exhibits the same physical rooted shape on both arms. -/
def interchangeableTrees (m : RawMolecule) (p a b : Nat) : Bool :=
  match alkylShape? m m.atomCount [p] p a, alkylShape? m m.atomCount [p] p b with
  | some x,some y => decide (x = y)
  | _,_ => false

theorem interchangeableTrees_iff (m : RawMolecule) (p a b : Nat) :
    interchangeableTrees m p a b = true ↔ ∃ shape,
      AlkylShape.Realizes m m.atomCount [p] p a shape ∧
      AlkylShape.Realizes m m.atomCount [p] p b shape := by
  simp only [← alkylShape_exact,interchangeableTrees]
  cases alkylShape? m m.atomCount [p] p a <;> cases alkylShape? m m.atomCount [p] p b <;> simp [eq_comm]

private def interchangeable (m : RawMolecule) (p q : Nat) : Bool := Id.run do
  let [a,b] := (m.writtenNeighbors p).erase q | return false
  if (hydrogens m p).length == 2 then return true
  if interchangeableTrees m p a b then return true
  return returnsByMethylene m p a b

inductive FarEnd where
  /-- A geometry-independent ordered pair of physical ligands. -/
  | alkyl (senior junior : Nat)
  | ring (face : RingFace)

private def simpleEnd? (m : RawMolecule) (head partner : Nat) : Option FarEnd := do
  if let [h] := hydrogens m partner then
    let [c] := (carbons m partner).erase head | none
    let _ ← alkylShape? m m.atomCount [partner] partner c
    return .alkyl c h
  return .ring (← face? m partner head)

private def farEnd? (m : RawMolecule) (head partner : Nat) : Option FarEnd :=
  simpleEnd? m head partner <|> do
    -- Reversal exchanges these equal CH₂ paths. Their constitutional keys tie.
    guard (faceSkeleton? m partner head).isNone
    guard (exocyclicAxis m partner head)
    let (senior,junior) ← strictReferences? m partner head
    return .alkyl senior junior

/-- When the alkene is the root, the returning ring path ends at a
duplicate carbon with phantom children. A pendant chain extending beyond the
methylene segment outranks that returning path. Exchange the two references
to account for this single change of parity in the auxiliary descriptor. -/
def FarEnd.auxiliary : FarEnd → FarEnd
  | .alkyl c h => .alkyl c h
  | .ring f => .ring (if f.longTail then { f with nearA := f.nearB, nearB := f.nearA } else f)

def RingFace.atOppositeCenter (f : RingFace) : RingFace :=
  { f with longTail := xor f.longTail f.contextDiff }

def FarEnd.atomAuxiliary : FarEnd → FarEnd
  | .ring f => (FarEnd.ring f.atOppositeCenter).auxiliary
  | .alkyl c h => .alkyl c h

private def FarEnd.references? (g : Geometry) : FarEnd → Option (Nat × Nat)
  | .alkyl s t => some (s,t)
  | .ring f => f.rReference? g

private def FarEnd.usesRule5 : FarEnd → Bool
  | .alkyl .. => false
  | .ring .. => true

/-- Rule 3 uses ordinary cis/trans for an alkyl/H terminus. With two ring
termini, Rule 5 uses seqCis/seqTrans after the far R₀/S₀ comparison. -/
def hand? (g : Geometry) (head partner : Nat) (f : RingFace) (far : FarEnd) : Option RS := do
  let (s,t) ← far.references? g
  let first ← cisArm? g head partner f.nearA f.nearB s t
  let arms := if first then [f.armA,f.armB] else [f.armB,f.armA]
  readback? g (arms ++ [f.alkyl,f.hydrogen])

private theorem side_reflect (p q x y : CartesianPoint3) :
    CartesianPoint3.rule3SideProduct p.reflectX q.reflectX x.reflectX y.reflectX =
      CartesianPoint3.rule3SideProduct p q x y := by
  simp only [CartesianPoint3.rule3SideProduct,CartesianPoint3.displacement,
    CartesianPoint3.reflectX,RationalVector3.dot,RationalVector3.cross]
  ring

private theorem pairing_exchange (x y z w : ℚ) :
    pairing? y x w z = (pairing? x y z w).map Bool.not := by
  unfold pairing?
  cases aligned x y z w <;> cases aligned y x w z <;> rfl

private theorem side_mirror (g : Geometry) (p q a s : Nat) :
    side? (mirror g) p q a s = side? g p q a s := by
  unfold side?
  rw [LocalizedGenericMarkedRecalculation.mapM_mirror]
  cases [p,q,a,s].mapM g with
  | none => rfl
  | some points =>
    rcases points with _ | ⟨pp, _ | ⟨qq, _ | ⟨xx, _ | ⟨yy, _ | rest⟩⟩⟩⟩ <;>
      simp [side_reflect]

private theorem cis_mirror (g : Geometry) (p q a b s t : Nat) :
    cisArm? (mirror g) p q a b s t = cisArm? g p q a b s t := by
  simp only [cisArm?,side_mirror]

private theorem cis_exchange (g : Geometry) (p q a b s t : Nat) :
    cisArm? g p q a b t s = (cisArm? g p q a b s t).map Bool.not := by
  dsimp only [cisArm?]
  cases side? g p q a s <;> cases side? g p q a t <;>
    cases side? g p q b s <;> cases side? g p q b t <;>
    first | rfl | exact pairing_exchange _ _ _ _

/-- For every geometry (including missing or degenerate readings), reflection
reverses the ordinary tetrahedral hand and preserves the paired-ring hand. -/
theorem hand_mirror (g : Geometry) (p q : Nat) (f : RingFace) (far : FarEnd) :
    hand? (mirror g) p q f far = match far with
      | .alkyl .. => (hand? g p q f far).map RS.swap
      | .ring .. => hand? g p q f far := by
  cases far with
  | alkyl s t =>
    simp only [hand?,FarEnd.references?,cis_mirror,Option.bind_eq_bind,Option.bind_some]
    cases h : cisArm? g p q f.nearA f.nearB s t <;>
      simp [LocalizedGenericMarkedRecalculation.readback_mirror]
  | ring other =>
    simp only [hand?,FarEnd.references?,RingFace.rReference?,LocalizedGenericMarkedRecalculation.readback_mirror]
    cases h : readback? g [other.armA,other.armB,other.alkyl,other.hydrogen] with
    | none => rfl
    | some v =>
      cases v <;> simp [RS.swap,cis_mirror]
      all_goals rw [cis_exchange g p q f.nearA f.nearB other.nearA other.nearB]
      all_goals cases h' : cisArm? g p q f.nearA f.nearB other.nearA other.nearB with
        | none => rfl
        | some k =>
          have swap := LocalizedMarkedTerminalGaugeSwap.readback_swap12 g f.armA f.armB f.alkyl f.hydrogen
          have twice (x : Option RS) : (x.map RS.swap).map RS.swap = x := by
            cases x with | none => rfl | some r => cases r <;> rfl
          cases k <;> simp only [Option.map_some,Bool.not_true,Bool.not_false,Option.bind_some,
            Bool.false_eq_true,if_false,if_true,List.cons_append,List.nil_append,swap,twice]

def pair? (g : Geometry) (head partner : Nat) (f : RingFace) (far : FarEnd) :
    Option RingNestedActivePair.Labels := do
  let h ← hand? g head partner f far
  return match far with
    | .alkyl .. => (.chiral h,.chiral h.swap)
    | .ring .. => (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h))

structure BondFrame where
  p : Nat
  q : Nat
  left : FarEnd
  right : FarEnd

/-- Recognize the shared bond and its two termini once per molecular report. -/
def frame? (m : RawMolecule) : Option BondFrame := do
  let [db] := m.bonds.filter (fun b => b.kind == ParsedBondKind.double) | none
  let left ← farEnd? m db.target db.source
  let right ← farEnd? m db.source db.target
  guard (left.usesRule5 || right.usesRule5 || exocyclicAxis m db.source db.target)
  return ⟨db.source,db.target,left,right⟩

/-- With an ordinary C/H far end, the opposite CH compares the two ring
arms by Rule 3 even when a pendant is independently stereogenic. Both ring
arms tie constitutionally. Moving the pendant across both is an even
permutation. This frame is used only for the atom report. -/
private def ordinaryAtomFrame? (m : RawMolecule) : Option BondFrame := do
  let [db] := m.bonds.filter (fun b => b.kind == ParsedBondKind.double) | none
  let (head,partner) := if (hydrogens m db.source).isEmpty then (db.source,db.target)
    else (db.target,db.source)
  let [h] := hydrogens m partner | none
  let [c] := (carbons m partner).erase head | none
  let (f,_) ← faceSkeleton? m head partner
  let reached := m.reachableAvoiding (m.atomCount + 1) f.center [f.alkyl] [f.alkyl]
  guard (!reached.contains head)
  let a ← key? m f.center f.armA
  let b ← key? m f.center f.armB
  let side ← key? m f.center f.alkyl
  guard (RawMolecule.compareCanonicalBranchKeys a b == .eq &&
    RawMolecule.compareCanonicalBranchKeys side a != .eq)
  return ⟨head,partner,.ring f,.alkyl c h⟩

/-- Compare the two senior endpoint ligands on the common double-bond axis. -/
def bondCis? (g : Geometry) (p q : Nat) (left right : FarEnd) : Option Bool := do
  let (a,b) ← left.references? g
  let (s,t) ← right.references? g
  cisArm? g p q a b s t

private theorem pairing_rows (x y z w : ℚ) :
    pairing? z w x y = (pairing? x y z w).map Bool.not := by
  rw [←pairing_exchange]
  simp [pairing?,aligned,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]

private theorem cis_rows (g : Geometry) (p q a b s t : Nat) :
    cisArm? g p q b a s t = (cisArm? g p q a b s t).map Bool.not := by
  dsimp only [cisArm?]
  cases side? g p q a s <;> cases side? g p q a t <;>
    cases side? g p q b s <;> cases side? g p q b t <;>
    first | rfl | exact pairing_rows _ _ _ _

private theorem references_mirror (g : Geometry) (e : FarEnd) :
    e.references? (mirror g) = (e.references? g).map
      (fun pair => if e.usesRule5 then pair.swap else pair) := by
  cases e with
  | alkyl s t => rfl
  | ring f =>
    simp only [FarEnd.references?,RingFace.rReference?,LocalizedGenericMarkedRecalculation.readback_mirror]
    cases readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] with
    | none => rfl
    | some v => cases v <;> rfl

private theorem bond_cis_mirror (g : Geometry) (p q : Nat) (l r : FarEnd) :
    bondCis? (mirror g) p q l r = (bondCis? g p q l r).map
      (fun cis => if l.usesRule5 != r.usesRule5 then !cis else cis) := by
  simp only [bondCis?,references_mirror]
  cases l.references? g with
  | none => rfl
  | some a =>
    cases r.references? g with
    | none => cases l.usesRule5 <;> rfl
    | some b =>
      obtain ⟨a,b'⟩ := a
      obtain ⟨s,t⟩ := b
      cases l.usesRule5 <;> cases r.usesRule5 <;> simp only [Bool.false_eq_true,if_false,if_true,
        Option.map_some,Option.bind_some,Option.bind_eq_bind,Prod.swap,cis_mirror]
      · cases cisArm? g p q a b' s t <;> rfl
      · exact cis_exchange _ _ _ _ _ _ _
      · exact cis_rows _ _ _ _ _ _ _
      · rw [cis_rows g p q a b' t s,cis_exchange g p q a b' s t]
        cases cisArm? g p q a b' s t with
        | none => rfl
        | some x => cases x <;> rfl

/-- A single measured spatial parity controls both stereogenic units. The
senior references are cis exactly when the tetrahedral hand at the ring
terminus reads R (uppercase or lowercase according to the far terminus). -/
theorem bond_center (g : Geometry) (p q : Nat) (f : RingFace) (far : FarEnd) :
    bondCis? g p q (.ring f) far = (hand? g p q f far).map (· == .R) := by
  have swap := LocalizedMarkedTerminalGaugeSwap.readback_swap12 g f.armA f.armB f.alkyl f.hydrogen
  simp only [bondCis?,hand?,show (FarEnd.ring f).references? g = f.rReference? g from rfl,RingFace.rReference?]
  cases hf : far.references? g with
  | none =>
    cases readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] <;> rfl
  | some st =>
    obtain ⟨s,t⟩ := st
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases hc : readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] with
    | none =>
      cases hd : cisArm? g p q f.nearA f.nearB s t with
      | none => rfl
      | some k => cases k <;> simp [swap,hc]
    | some h =>
      cases h <;> simp only [Option.bind_some,beq_self_eq_true,if_true]
      all_goals
        simp [cis_rows g p q f.nearA f.nearB s t]
        cases hd : cisArm? g p q f.nearA f.nearB s t with
        | none => rfl
        | some k => cases k <;> simp [swap,hc,RS.swap]

private theorem side_swap (g : Geometry) (p q a s : Nat) :
    side? g q p s a = side? g p q a s := by
  unfold side?
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def]
  cases g p <;> cases g q <;> cases g a <;> cases g s <;>
    simp [CartesianPoint3.rule3SideProduct_swap]

private theorem pairing_transpose (x y z w : ℚ) :
    pairing? x z y w = pairing? x y z w := by
  simp [pairing?,aligned,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]

private theorem cis_transpose (g : Geometry) (p q a b s t : Nat) :
    cisArm? g q p s t a b = cisArm? g p q a b s t := by
  dsimp only [cisArm?]
  rw [side_swap g p q a s,side_swap g p q b s,side_swap g p q a t,side_swap g p q b t]
  cases side? g p q a s <;> cases side? g p q a t <;>
    cases side? g p q b s <;> cases side? g p q b t <;>
    first | rfl | exact pairing_transpose _ _ _ _

theorem bond_swap (g : Geometry) (p q : Nat) (x y : FarEnd) :
    bondCis? g q p y x = bondCis? g p q x y := by
  unfold bondCis?
  cases x.references? g <;> cases y.references? g <;> simp [cis_transpose g p q]

/-- Before applying endpoint-specific tail corrections, exchanging the two
ring frames gives the same hand. See coupled_ring_parity for molecular hands. -/
theorem ring_hands_equal (g : Geometry) (p q : Nat) (l r : RingFace) :
    hand? g p q l (.ring r) = hand? g q p r (.ring l) := by
  have eqn := bond_swap g p q (.ring l) (.ring r)
  rw [bond_center,bond_center] at eqn
  let decode (b : Bool) : RS := if b then .R else .S
  have back (v : Option RS) : (v.map (· == .R)).map decode = v := by
    cases v with | none => rfl | some h => cases h <;> rfl
  exact (back _).symm.trans ((congrArg (Option.map decode) eqn.symm).trans (back _))

/-- In the bond-rooted frame the senior references are cis for R when the
pendant leaves the order even and S when it introduces an odd permutation. -/
theorem auxiliary_bond_center (g : Geometry) (p q : Nat) (f : RingFace) (far : FarEnd) :
    bondCis? g p q (FarEnd.ring f).auxiliary far.auxiliary =
      (hand? g p q f far.auxiliary).map (fun h => h == (if f.longTail then .S else .R)) := by
  cases ht : f.longTail with
  | false => simpa [FarEnd.auxiliary,ht] using bond_center g p q f far.auxiliary
  | true =>
    simp only [FarEnd.auxiliary,ht,if_true] at *
    let f' := { f with nearA := f.nearB, nearB := f.nearA }
    change bondCis? g p q (.ring f') far.auxiliary = (hand? g p q f far.auxiliary).map (· == .S)
    rw [bond_center]
    unfold hand?
    cases hf : far.auxiliary.references? g with
    | none => rfl
    | some st =>
      obtain ⟨s,t⟩ := st
      simp only [f',Option.bind_eq_bind,Option.bind_some,cis_rows g p q f.nearA f.nearB s t]
      cases hc : cisArm? g p q f.nearA f.nearB s t with
      | none => rfl
      | some k =>
        have swap := LocalizedMarkedTerminalGaugeSwap.readback_swap12 g f.armA f.armB f.alkyl f.hydrogen
        cases k <;> simp [swap] <;>
          cases h : readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] with
          | none => rfl
          | some v => cases v <;> rfl

/-- Both bond-rooted frames recover a common parity after the two local
corrections. Opposite-centre references use opposite_center_parity. -/
theorem coupled_ring_parity (g : Geometry) (p q : Nat) (l r : RingFace) :
    (hand? g p q l (FarEnd.ring r).auxiliary).map (fun h => h == (if l.longTail then .S else .R)) =
    (hand? g q p r (FarEnd.ring l).auxiliary).map (fun h => h == (if r.longTail then .S else .R)) := by
  rw [← auxiliary_bond_center, ← auxiliary_bond_center, bond_swap]

/-- For the actual atom-report references, even when the bond-rooted and
opposite-centre-rooted priorities differ, either end recovers one common parity. -/
theorem opposite_center_parity (g : Geometry) (p q : Nat) (l r : RingFace) :
    (hand? g p q l (FarEnd.ring r).atomAuxiliary).map
      (fun h => h == (if l.atOppositeCenter.longTail then .S else .R)) =
    (hand? g q p r (FarEnd.ring l).atomAuxiliary).map
      (fun h => h == (if r.atOppositeCenter.longTail then .S else .R)) :=
  coupled_ring_parity g p q l.atOppositeCenter r.atOppositeCenter

/-- From a secondary alkyl mark the incoming chain reaches the ring CH
(two forward carbons). It beats a linear outgoing chain of every length. -/
theorem ringward_beats_linear (r t : Nat) (rest : List (List Nat)) :
    compare (List.replicate r [6,1,1] ++ [6,6,1]::rest) (chainProfile t [1,1,1]) = .gt := by
  induction r generalizing t with
  | zero => cases t <;> rfl
  | succ r ih => cases t with
    | zero => rfl
    | succ t => exact ih t

theorem linear_order (t u : Nat) :
    compare (chainProfile t [1,1,1]) (chainProfile u [1,1,1]) =
      (if t < u then .lt else if u < t then .gt else .eq) := by
  induction t generalizing u with
  | zero => cases u <;> rfl
  | succ t ih => cases u with
    | zero => rfl
    | succ u =>
      change compare (chainProfile t [1,1,1]) (chainProfile u [1,1,1]) = _
      simpa only [Nat.succ_lt_succ_iff] using ih u

/-- A single stereogenic methine in a pendant alkyl. The path back to the
ring outranks either linear child: after a common CH₂ prefix it reaches the
ring CH with two forward carbons, or the other chain has already ended. -/
structure PendantMark where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat

private def PendantMark.hand? (m : PendantMark) (g : Geometry) :=
  readback? g [m.first,m.second,m.third,m.fourth]

/-- The two occurrences of the ring CH have opposite auxiliaries. Appending
the same distal hand gives one like and one unlike pair (Rule 4b). -/
def markedReference? (g : Geometry) (face : RingFace) (mark : PendantMark) : Option FarEnd := do
  let (r,s) ← face.rReference? g
  let distal ← mark.hand? g
  return if distal == .R then .alkyl r s else .alkyl s r

/-- Reflection reverses both auxiliaries, so the physical ligand with the
like pair is invariant, including failure of either geometric reading. -/
theorem markedReference_mirror (g : Geometry) (f : RingFace) (m : PendantMark) :
    markedReference? (mirror g) f m = markedReference? g f m := by
  simp only [markedReference?,RingFace.rReference?,PendantMark.hand?,
    LocalizedGenericMarkedRecalculation.readback_mirror]
  cases readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] with
  | none => rfl
  | some a =>
    cases readback? g [m.first,m.second,m.third,m.fourth] with
    | none => cases a <;> rfl
    | some b => cases a <;> cases b <;> rfl

/-- Three Rule 1a spheres around a pendant mark. Children remain grouped by
parent. Equal atomic-number parents are ordered by their child triples.
The nearest ring-closure node can occur in sphere three but its children
cannot occur there, since each ring arm contains at least one methylene. -/
def pendantWord (m : RawMolecule) (root n : Nat) : List (List Nat) :=
  let children := (m.writtenNeighbors n).erase root
  let groups := children.map fun c =>
    let zs := ((m.writtenNeighbors c).erase n).map m.atomZAt
    (m.atomZAt c,zs.insertionSort (· ≥ ·))
  let ranked := groups.insertionSort (· ≥ ·)
  [[m.atomZAt n],ranked.map Prod.fst,ranked.flatMap Prod.snd]

private def packMark? : List Nat → Option PendantMark
  | [a,b,c,d] => some ⟨a,b,c,d⟩
  | _ => none

private theorem extend_strict {a b : List (List Nat)} (lengths : a.length = b.length)
    (lt : a < b) (l r : List (List Nat)) : a ++ l < b ++ r := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at lengths
    | cons y ys =>
      rw [List.cons_lt_cons_iff] at lt
      apply List.cons_lt_cons_iff.mpr
      rcases lt with h | ⟨eqn,rest⟩
      · exact Or.inl h
      · exact Or.inr ⟨eqn,ih (by simpa using lengths) rest⟩

private def strictPendant? (m : RawMolecule) (root : Nat) : Option PendantMark := do
  let order := (m.writtenNeighbors root).insertionSort
    fun a b => decide (pendantWord m root a ≥ pendantWord m root b)
  guard (order.Pairwise fun a b => pendantWord m root a > pendantWord m root b)
  packMark? order

/-- Once all four local priorities are strict, deeper stereo information
cannot reverse any comparison. Each ligand may have its own continuation. -/
theorem strict_pendant_priority {m : RawMolecule} {root : Nat} {mark : PendantMark}
    (got : strictPendant? m root = some mark) (later : Nat → List (List Nat)) :
    let ns := [mark.first,mark.second,mark.third,mark.fourth]
    ns.Perm (m.writtenNeighbors root) ∧
      ns.Pairwise (fun a b => pendantWord m root a ++ later a > pendantWord m root b ++ later b) := by
  let order := (m.writtenNeighbors root).insertionSort
    fun a b => decide (pendantWord m root a ≥ pendantWord m root b)
  have perm := (m.writtenNeighbors root).perm_insertionSort
    (fun a b => decide (pendantWord m root a ≥ pendantWord m root b))
  change order.Perm _ at perm
  change (do guard (order.Pairwise fun a b => pendantWord m root a > pendantWord m root b)
             packMark? order) = some mark at got
  by_cases strict : order.Pairwise fun a b => pendantWord m root a > pendantWord m root b
  · simp [strict] at got
    rcases e : order with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨z,zs⟩⟩⟩⟩⟩ <;> simp [e,packMark?] at got
    subst mark
    refine ⟨e ▸ perm, (e ▸ strict : [a,b,c,d].Pairwise _).imp ?_⟩
    intro x y lt
    exact extend_strict (by rfl) lt _ _
  · simp [strict] at got

private def linearMark? (m : RawMolecule) (tip incoming : Nat) : Option PendantMark := do
  let [x,y] := (carbons m tip).erase incoming | none
  let [h] := hydrogens m tip | none
  let lx ← alkylLength? m tip x
  let ly ← alkylLength? m tip y
  guard (lx != ly)
  return if lx > ly then ⟨incoming,x,y,h⟩ else ⟨incoming,y,x,h⟩

private def forwardNumbers (m : RawMolecule) (prev n : Nat) :=
  (((m.writtenNeighbors n).erase prev).map m.atomZAt).insertionSort (· ≥ ·)

private def tipProfile? (m : RawMolecule) (prev n : Nat) : Option (Nat × List Nat) := do
  let (path,last) ← trace? m m.atomCount prev n
  return (path.length,forwardNumbers m (path.getLast?.getD prev) last)

/-- At the first sphere that departs from two methylenes, higher-priority
children of the same parent come first. Later entries are immaterial once
one triplet differs. -/
def pairedLayer (a b : Nat × List Nat) (i : Nat) : List Nat :=
  let layer := fun (x : Nat × List Nat) => if i < x.1 then [6,1,1] else x.2
  let x := layer a
  let y := layer b
  if x < y then y ++ x else x ++ y

def pairedArmOrder (a b : Nat × List Nat) (k : Nat) (v : ArmView) : Ordering :=
  compare ((List.range k).map (pairedLayer a b) ++ [pairedLayer a b k])
    (List.replicate k [6,1,1,6,1,1] ++ [v.layers.1 ++ [0,0,0]])

/-- The incoming direction contains a ring-closure duplicate. The paired
acyclic twigs have only real H/C children at their first non-methylene.
The two words therefore separate at or before the duplicate's children,
for arbitrary twig lengths, ring size, and independent deeper continuations. -/
theorem paired_arm_cutoff (a b : Nat × List Nat) (k : Nat) (v : ArmView)
    (ha : 0 ∉ a.2) (hb : 0 ∉ b.2) (x y : List (List Nat)) :
    let l := (List.range k).map (pairedLayer a b) ++ [pairedLayer a b k]
    let r := List.replicate k [6,1,1,6,1,1] ++ [v.layers.1 ++ [0,0,0]]
    pairedArmOrder a b k v ≠ .eq ∧ compare (l ++ x) (r ++ y) = pairedArmOrder a b k v := by
  dsimp only
  let l := (List.range k).map (pairedLayer a b) ++ [pairedLayer a b k]
  let r := List.replicate k [6,1,1,6,1,1] ++ [v.layers.1 ++ [0,0,0]]
  change compare l r ≠ .eq ∧ compare (l ++ x) (r ++ y) = compare l r
  have len : l.length = r.length := by simp [l,r]
  have positive : 0 ∉ pairedLayer a b k := by
    dsimp only [pairedLayer]
    split_ifs <;> simp_all
  have ne : l ≠ r := by
    intro eqn
    have last := congrArg List.getLast? eqn
    simp [l,r] at last
    exact positive (last ▸ (by simp : 0 ∈ v.layers.1 ++ [0,0,0]))
  have cmp : ∀ u w : List (List Nat), compare u w = .lt ↔ u < w := by
    exact DeclarativeCIP.compareLex_eq_lt_iff_of compare
      (DeclarativeCIP.compareLex_eq_lt_iff_of compare (fun _ _ => compare_lt_iff_lt)
        (fun _ _ => Std.compare_eq_eq_iff_eq)) (fun _ _ => Std.compare_eq_eq_iff_eq)
  refine ⟨fun h => ne (Std.compare_eq_eq_iff_eq.mp h),?_⟩
  cases h : compare l r with
  | eq => exact (ne (Std.compare_eq_eq_iff_eq.mp h)).elim
  | lt => exact (cmp _ _).mpr (extend_strict len ((cmp _ _).mp h) x y)
  | gt =>
    have back : compare r l = .lt := by rw [Std.OrientedOrd.eq_swap (a := r) (b := l),h]; rfl
    have extended := (cmp _ _).mpr (extend_strict len.symm ((cmp _ _).mp back) y x)
    rw [Std.OrientedOrd.eq_swap (a := l ++ x) (b := r ++ y),extended]
    rfl

/-- Compare an acyclic outward ligand against the incoming ring direction
at a pendant stereocentre. Prior to the ring CH there is a single CH₂ path.
After that CH, at most two paths have to be followed to the duplicate. -/
private def againstRing? (m : RawMolecule) (tip n t k : Nat) (v : ArmView) : Option Ordering := do
  if m.atomZAt n == 1 then return .lt
  let (path,stop) ← trace? m m.atomCount tip n
  let prev := path.getLast?.getD tip
  let zs := forwardNumbers m prev stop
  if path.length < t then return compare zs [6,1,1]
  if t < path.length then return .lt
  if zs != [6,6,1] then return compare zs [6,6,1]
  let [a,b] := (carbons m stop).erase prev | none
  return pairedArmOrder (← tipProfile? m stop a) (← tipProfile? m stop b) k v

private def cutMark? (m : RawMolecule) (tip incoming t k : Nat) (v : ArmView) : Option PendantMark := do
  let outward := (m.writtenNeighbors tip).erase incoming
  let rows ← outward.mapM fun n => do
    return (n,← key? m tip n,← againstRing? m tip n t k v)
  let ranked := rows.insertionSort fun a b => RawMolecule.compareCanonicalBranchKeys a.2.1 b.2.1 != .lt
  guard (ranked.Pairwise fun a b => RawMolecule.compareCanonicalBranchKeys a.2.1 b.2.1 = .gt)
  let higher := ranked.takeWhile fun a => a.2.2 == .gt
  let lower := ranked.drop higher.length
  guard (lower.all fun a => a.2.2 == .lt)
  packMark? (higher.map Prod.fst ++ [incoming] ++ lower.map Prod.fst)

/-- Two constitutionally identical outgoing secondary alkyl groups. Each
contains one ordinary chiral methine followed by two unequal linear chains. -/
structure TwinMark where
  center : Nat
  incoming : Nat
  x : Nat
  y : Nat
  hydrogen : Nat
  first : PendantMark
  second : PendantMark

private def twigMark? (m : RawMolecule) (p x : Nat) : Option PendantMark := do
  let (path,tip) ← trace? m m.atomCount p x
  linearMark? m tip (path.getLast?.getD p)

private def twinMark? (m : RawMolecule) (tip incoming : Nat) : Option TwinMark := do
  let [x,y] := (carbons m tip).erase incoming | none
  let [h] := hydrogens m tip | none
  let left ← twigMark? m tip x
  let right ← twigMark? m tip y
  let a ← key? m tip x
  let b ← key? m tip y
  guard (RawMolecule.compareCanonicalBranchKeys a b == .eq)
  return ⟨tip,incoming,x,y,h,left,right⟩

/-- Like twig hands leave equivalent ligands. Opposite twig hands create a
pseudoasymmetric centre, with the R twig preceding the S twig. The incoming
group can pass both tied constitutional ligands only by an even permutation. -/
def TwinMark.forkHand? (t : TwinMark) (g : Geometry) : Option (Option RS) := do
  let a ← t.first.hand? g
  let b ← t.second.hand? g
  if a == b then return none
  let ns := if a == .R then [t.x,t.y] else [t.y,t.x]
  return some (← readback? g (ns ++ [t.incoming,t.hydrogen]))

/-- Reflection preserves both the completed absence for equal twig hands and
the lowercase hand for opposite twig hands, on every coordinate table. -/
theorem twin_fork_mirror (g : Geometry) (t : TwinMark) :
    t.forkHand? (mirror g) = t.forkHand? g := by
  simp only [TwinMark.forkHand?,PendantMark.hand?,LocalizedGenericMarkedRecalculation.readback_mirror]
  cases readback? g [t.first.first,t.first.second,t.first.third,t.first.fourth] with
  | none => rfl
  | some a =>
    cases readback? g [t.second.first,t.second.second,t.second.third,t.second.fourth] with
    | none => cases a <;> rfl
    | some b =>
      have swap := LocalizedMarkedTerminalGaugeSwap.readback_swap12 g t.x t.y t.incoming t.hydrogen
      cases a <;> cases b <;> first | rfl | simp [swap,RS.swap]
      all_goals cases h : readback? g [t.x,t.y,t.incoming,t.hydrogen] with
        | none => rfl
        | some v => cases v <;> rfl

private structure SidePaths where
  ring : RingCyclicPendant.SideRing
  length : Nat
  first : List Nat
  second : List Nat

/-- Both addresses begin at the methyl-bearing CH and end at the same fork
through different occurrences of the side ring's attachment atom. -/
private def sidePaths? (m : RawMolecule) (fork entry : Nat) : Option SidePaths := do
  let (s,n) ← faceSkeleton? m entry fork
  let [h] := hydrogens m entry | none
  guard ((hydrogens m s.alkyl).length == 3)
  let path := fun arm => do
    let (chain,stop) ← trace? m m.atomCount s.center arm
    guard (stop == entry)
    return s.center :: chain ++ [entry,fork]
  return ⟨⟨entry,s.center,s.nearA,s.nearB,s.armA,s.armB,h,s.alkyl,s.hydrogen⟩,n,
    ← path s.armA,← path s.armB⟩

private def cyclicSide? (m : RawMolecule) (main fork entry other k : Nat) :
    Option (RingCyclicPendant.SideRing × Nat) := do
  let s ← sidePaths? m fork entry
  let valid := fun path => if k ≤ s.length then
    RingCyclicPendant.verifiedPath m path main other entry k s.length
    else RingCyclicPendant.forkProfiles? m path main other entry ==
      some (RingCyclicPendant.alkene k,RingCyclicPendant.intact s.length,RingCyclicPendant.cut s.length)
  guard (valid s.first && valid s.second)
  return (s.ring,s.length)

private def cyclicFork? (m : RawMolecule) (main fork k : Nat) : Option RingCyclicPendant.Fork := do
  let [x,y] := (carbons m fork).erase main | none
  let [h] := hydrogens m fork | none
  let (a,n) ← cyclicSide? m main fork x y k
  let (b,n') ← cyclicSide? m main fork y x k
  guard (n == n')
  return ⟨fork,main,h,a,b⟩

/-- Four different root contexts can rank the same three carbon ligands.
Retain each frame in the order measured in that context. -/
private structure ForkFrames where
  physical : PendantMark
  bond : PendantMark
  leftDistal : PendantMark
  rightDistal : PendantMark

/-- Verify every listed fork occurrence against its three expected profiles,
then extract a strictly ranked tetrahedral frame. -/
def cyclicProfileMark? (m : RawMolecule) (t : RingCyclicPendant.Fork) (partner : Option Nat)
    (paths : List (List Nat)) (central left right : RingCyclicPendant.Profile) : Option PendantMark := do
  let read := fun path => RingCyclicPendant.forkProfilesAt? m partner path t.main t.left.entry t.right.entry
  guard (!paths.isEmpty && paths.all fun path => read path == some (central,left,right))
  packMark? (← RingCyclicPendant.profileOrder? t.main t.left.entry t.right.entry t.hydrogen central left right)

private theorem packed_ids {ids : List Nat} {p : PendantMark} (ok : packMark? ids = some p) :
    ids = [p.first,p.second,p.third,p.fourth] := by
  unfold packMark? at ok
  split at ok
  · cases ok
    rfl
  · contradiction

private theorem measured_order (m : RawMolecule) (t : RingCyclicPendant.Fork) (partner : Option Nat)
    (paths : List (List Nat)) (x y z : RingCyclicPendant.Profile) (mark : PendantMark)
    (got : cyclicProfileMark? m t partner paths x y z = some mark) :
    (∀ path ∈ paths, RingCyclicPendant.forkProfilesAt? m partner path t.main t.left.entry t.right.entry =
      some (x,y,z)) ∧
    RingCyclicPendant.profileOrder? t.main t.left.entry t.right.entry t.hydrogen x y z =
      some [mark.first,mark.second,mark.third,mark.fourth] := by
  let read := fun path => RingCyclicPendant.forkProfilesAt? m partner path t.main t.left.entry t.right.entry
  let ranked := RingCyclicPendant.profileOrder? t.main t.left.entry t.right.entry t.hydrogen x y z
  change (do
    guard (!paths.isEmpty && paths.all fun path => read path == some (x,y,z))
    packMark? (← ranked)) = some mark at got
  cases eqn : (!paths.isEmpty && paths.all fun path => read path == some (x,y,z)) with
  | false => simp [eqn] at got
  | true =>
    have reads := (Bool.and_eq_true_iff.mp eqn).2
    refine ⟨fun path mem => beq_iff_eq.mp (List.all_eq_true.mp reads path mem),?_⟩
    change ranked = _
    cases hr : ranked with
    | none => simp [eqn,hr] at got
    | some ids =>
      simp [eqn,hr] at got
      exact congrArg some (packed_ids got)

/-- A pair of successful molecular reads puts the actual coordinate frames
under the crossing law. The first equality records the bond-rooted profiles
on every supplied path. -/
theorem molecular_fork_crossing (m : RawMolecule) (g : Geometry) (t : RingCyclicPendant.Fork)
    (far k s l : Nat) (sl : s < l) (paths : List (List Nat)) (physical axis : PendantMark)
    (physicalRead : cyclicProfileMark? m t none [[t.center]] (RingCyclicPendant.alkene k)
      (RingCyclicPendant.intact s) (RingCyclicPendant.intact l) = some physical)
    (bondRead : cyclicProfileMark? m t (some far) paths (RingCyclicPendant.bondCore k)
      (RingCyclicPendant.intact s) (RingCyclicPendant.intact l) = some axis) :
    (∀ path ∈ paths, RingCyclicPendant.forkProfilesAt? m (some far) path t.main t.left.entry t.right.entry =
      some (RingCyclicPendant.bondCore k,RingCyclicPendant.intact s,RingCyclicPendant.intact l)) ∧
    readback? g [axis.first,axis.second,axis.third,axis.fourth] =
      (let hand := readback? g [physical.first,physical.second,physical.third,physical.fourth]
       if k = s ∨ k = l then hand.map RS.swap else hand) := by
  have pa := measured_order _ _ _ _ _ _ _ _ physicalRead
  have ba := measured_order _ _ _ _ _ _ _ _ bondRead
  refine ⟨ba.1,?_⟩
  simpa only [pa.2,ba.2,Option.bind_some] using
    RingCyclicPendant.fork_hand_crossing g t.main t.left.entry t.right.entry t.hydrogen k s l sl

private def mixedFork? (m : RawMolecule) (head partner : Nat) (f : RingFace) (fork k : Nat) :
    Option (RingCyclicPendant.Fork × ForkFrames) := do
  let [x,y] := (carbons m fork).erase f.center | none
  let [h] := hydrogens m fork | none
  let a ← sidePaths? m fork x
  let b ← sidePaths? m fork y
  guard (a.length != b.length)
  let (a,b) := if a.length < b.length then (a,b) else (b,a)
  let t : RingCyclicPendant.Fork := ⟨fork,f.center,h,a.ring,b.ring⟩
  let path := fun arm => do
    let (chain,stop) ← trace? m m.atomCount head arm
    guard (stop == f.center)
    return head :: chain ++ [stop,fork]
  let central := RingCyclicPendant.alkene k
  let left := RingCyclicPendant.intact a.length
  let right := RingCyclicPendant.intact b.length
  let physical ← cyclicProfileMark? m t none [[fork]] central left right
  let bond ← cyclicProfileMark? m t (some partner) [← path f.nearA,← path f.nearB]
    (RingCyclicPendant.bondCore k) left right
  let leftDistal ← cyclicProfileMark? m t none [a.first,a.second] central (RingCyclicPendant.cut a.length) right
  let rightDistal ← cyclicProfileMark? m t none [b.first,b.second] central left (RingCyclicPendant.cut b.length)
  return (t,⟨physical,bond,leftDistal,rightDistal⟩)

private inductive MarkedEnd where
  | plain (endFrame : FarEnd)
  | marked (face : RingFace) (bondMark atomMark : PendantMark)
  | twins (face : RingFace) (pair : TwinMark)
  | cyclic (face : RingFace) (fork : RingCyclicPendant.Fork)
  | mixed (face : RingFace) (fork : RingCyclicPendant.Fork) (frames : ForkFrames)

private def markedEnd? (m : RawMolecule) (partner head : Nat) : Option MarkedEnd := do
  if let some e := farEnd? m partner head then return .plain e
  let (f,k) ← faceSkeleton? m head partner
  let (stem,tip) ← trace? m m.atomCount f.center f.alkyl
  let incoming := stem.getLast?.getD f.center
  let tree := readAlkyl? (fun (_ : List Unit) => some ()) m m.atomCount
  if (tree [f.center] f.center f.alkyl).isNone then
    guard (stem.isEmpty && (hydrogens m partner).length == 1)
    if let some (t,ranks) := mixedFork? m head partner f tip k then return .mixed f t ranks
    return .cyclic f (← cyclicFork? m f.center tip k)
  let simple := linearMark? m tip incoming <|> strictPendant? m tip
  let children := (carbons m tip).erase incoming
  let shell := (children.map fun c =>
    (((m.writtenNeighbors c).erase tip).map m.atomZAt).insertionSort (· ≥ ·)).insertionSort (· ≥ ·)
  let numbers := (((m.writtenNeighbors tip).erase incoming).map m.atomZAt).insertionSort (· ≥ ·)
  let (bond,remote) := profileFlips stem.length k numbers shell.flatten
  let ranked := {f with longTail := bond, contextDiff := xor bond remote}
  if let some mark := simple then return .marked ranked mark mark
  if let some bondMark := cutMark? m tip incoming stem.length k .bond then
    return .marked ranked bondMark (← cutMark? m tip incoming stem.length k .remote)
  return .twins ranked (← twinMark? m tip incoming)

private def MarkedEnd.face? : MarkedEnd → Option RingFace
  | .plain (.ring f) | .marked f .. | .twins f _ | .cyclic f _ | .mixed f .. => some f
  | .plain (.alkyl ..) => none

/-- Equivalent pendant rings give no fork auxiliary. The central ring's
enantiomorphic arms are then ordered by the opposite CH under Rule 5. -/
def cyclicReference? (g : Geometry) (f : RingFace) (t : RingCyclicPendant.Fork) : Option FarEnd := do
  match ← t.ranking? g with
  | none => return .ring f
  | some (a,b) => markedReference? g f ⟨a,b,t.main,t.hydrogen⟩

private def MarkedEnd.reference? (g : Geometry) (atAtom : Bool) : MarkedEnd → Option FarEnd
  | .plain e => some (if atAtom then e.atomAuxiliary else e.auxiliary)
  | .marked f b a => do
    let .ring ranked := (if atAtom then (FarEnd.ring f).atomAuxiliary else (FarEnd.ring f).auxiliary) | none
    markedReference? g ranked (if atAtom then a else b)

  | .mixed f _ ranks => markedReference? g f ranks.bond
  | .cyclic f t => cyclicReference? g f t
  | .twins f t => do
    let e := if atAtom then (FarEnd.ring f).atomAuxiliary else (FarEnd.ring f).auxiliary
    let .ring ranked := e | none
    let a ← t.first.hand? g
    let b ← t.second.hand? g
    if a == b then return ← markedReference? g ranked t.first
    return e

private theorem MarkedEnd.reference_mirror (g : Geometry) (atAtom : Bool) (e : MarkedEnd) :
    e.reference? (mirror g) atAtom = e.reference? g atAtom := by
  cases e with
  | plain => rfl
  | marked f b a =>
    cases atAtom <;> simp [MarkedEnd.reference?,FarEnd.auxiliary,FarEnd.atomAuxiliary,markedReference_mirror]
  | mixed f _ ranks => exact markedReference_mirror g f ranks.bond
  | cyclic f t =>
    simp only [MarkedEnd.reference?,cyclicReference?,RingCyclicPendant.ranking_mirror]
    cases t.ranking? g with
    | none => rfl
    | some o => cases o <;> simp [markedReference_mirror]
  | twins f t =>
    cases atAtom <;>
      simp only [MarkedEnd.reference?,FarEnd.atomAuxiliary,FarEnd.auxiliary,if_true,if_false,
        Bool.false_eq_true,PendantMark.hand?,LocalizedGenericMarkedRecalculation.readback_mirror,
        markedReference_mirror]
    all_goals
      cases readback? g [t.first.first,t.first.second,t.first.third,t.first.fourth] with
      | none => rfl
      | some a =>
        cases readback? g [t.second.first,t.second.second,t.second.third,t.second.fourth] with
        | none => cases a <;> rfl
        | some b => cases a <;> cases b <;> rfl

private structure MarkedFrame where
  p : Nat
  q : Nat
  left : MarkedEnd
  right : MarkedEnd

private def markedFrame? (m : RawMolecule) : Option MarkedFrame := do
  let [db] := m.bonds.filter (fun b => b.kind == ParsedBondKind.double) | none
  let l ← markedEnd? m db.target db.source
  let r ← markedEnd? m db.source db.target
  match l,r with
  | .plain _, .plain _ => none
  | _, _ => return ⟨db.source,db.target,l,r⟩

private def MarkedFrame.atomRow? (fr : MarkedFrame) (m : RawMolecule) (g : SpatialConfiguration)
    (root : Nat) : Option (Nat × Option RingNestedActivePair.Labels) := do
  let geom : Geometry := fun n => g.positions[n]?
  if let some f := fr.left.face? then
    if root == f.center then return (root,some (← pair? geom fr.p fr.q f (← fr.right.reference? geom true)))
  if let some f := fr.right.face? then
    if root == f.center then return (root,some (← pair? geom fr.q fr.p f (← fr.left.reference? geom true)))
  for e in [fr.left,fr.right] do
    if let .twins _ t := e then
      if root == t.center then
        return (root,(← t.forkHand? geom).map fun h =>
          (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h)))
    let cyclic := match e with
      | .cyclic _ t => some (t,none)
      | .mixed _ t ranks => some (t,some ranks)
      | _ => none
    if let some (t,ranks) := cyclic then
      if root == t.center then
        let h ← match ranks with
          | some marks => (marks.physical.hand? geom).map some
          | none => t.physicalHand? geom
        return (root,h.map fun v => (.chiral v,.chiral v.swap))
      for (s,other,mark) in [(t.left,t.right,ranks.map (·.leftDistal)),
          (t.right,t.left,ranks.map (·.rightDistal))] do
        if root == s.entry then
          let h := pseudoRSOfRS (← s.entrySense? geom t.center)
          return (root,some (.pseudoasymmetric h,.pseudoasymmetric h))
        if root == s.distal then
          let h ← match mark with
            | some order => do s.distalFrom? geom t.center (← order.hand? geom)
            | none => t.distalHand? geom s other
          return (root,some (.chiral h,.chiral h.swap))
  if repeatedAlkyl m root || ((m.writtenNeighbors root).length == 4 && plainRingAt m root) then return (root,none)
  row? m g root

/-- Reflection interchanges the two sequence descriptors of a double bond.
Ordinary E and Z are invariant. -/
def reflectBondOutcome : StereoOutcome → StereoOutcome
  | .enantiomorphicDoubleBond .seqCis => .enantiomorphicDoubleBond .seqTrans
  | .enantiomorphicDoubleBond .seqTrans => .enantiomorphicDoubleBond .seqCis
  | x => x

def frameOutcome? (geom : Geometry) (p q : Nat) (l r : FarEnd) : Option StereoOutcome := do
  let cis ← bondCis? geom p q l r
  AuthoritativeChemicalInput.aromaticCanonicalOrdinaryDoubleBondPlanarOutcome?
    l.usesRule5 r.usesRule5 (if cis then .seqcis else .seqtrans)

/-- Geometry of any two constitutionally ranked ends. The four signed
cross-products determine Z or E. Missing or inconsistent coordinates propagate
as an undetermined result. -/
theorem strict_frame_geometry (g : Geometry) (p q a b s t : Nat) :
    frameOutcome? g p q (.alkyl a b) (.alkyl s t) =
      (cisArm? g p q a b s t).map (fun cis => .alkene (if cis then .Z else .E)) := by
  change (do let cis ← cisArm? g p q a b s t
             AuthoritativeChemicalInput.aromaticCanonicalOrdinaryDoubleBondPlanarOutcome?
               false false (if cis then .seqcis else .seqtrans)) = _
  cases cisArm? g p q a b s t with
  | none => rfl
  | some cis => cases cis <;> rfl

/-- On the recognized C/H far end a completed attachment tie makes the
bond seqCis exactly when the opposite central CH reads R. -/
theorem tied_cyclic_bond (g : Geometry) (f : RingFace) (t : RingCyclicPendant.Fork)
    (p q c h : Nat) (tie : t.ranking? g = some none) :
    ((cyclicReference? g f t).bind fun e => frameOutcome? g p q e (.alkyl c h)) =
      (hand? g p q f (.alkyl c h)).map (fun v => .enantiomorphicDoubleBond
        (if v == .R then .seqCis else .seqTrans)) := by
  have ref : cyclicReference? g f t = some (.ring f) := by simp [cyclicReference?,tie]
  rw [ref]
  simp only [Option.bind_some,frameOutcome?,bond_center]
  cases hand? g p q f (.alkyl c h) with
  | none => rfl
  | some v => cases v <;> rfl

private theorem frameOutcome_mirror (g : Geometry) (p q : Nat) (l r : FarEnd) :
    frameOutcome? (mirror g) p q l r = (frameOutcome? g p q l r).map reflectBondOutcome := by
  simp only [frameOutcome?,bond_cis_mirror]
  cases bondCis? g p q l r with
  | none => rfl
  | some b => cases l.usesRule5 <;> cases r.usesRule5 <;> cases b <;> rfl

private inductive AdjacentEnd where
  | strict (a b : Nat)
  | unresolved (a b : Nat)
  | interchangeable (a b : Nat)
  | pair (marks : RingPairedAxis.Pair)
  | face (other : RingFace)
  | marked (face : RingFace) (bondMark : PendantMark)

private def adjacentEnd? (m : RawMolecule) (p q : Nat) : Option AdjacentEnd := do
  if let some pair := RingPairedAxis.pair? m p q then return .pair pair
  if let some f := face? m p q then return .face f
  if let some (.marked f bondMark _) := markedEnd? m q p then return .marked f bondMark
  let [a,b] := (m.writtenNeighbors p).erase q | none
  if interchangeable m p q then return .interchangeable a b
  if let some (senior,junior) := strictReferences? m p q then return .strict senior junior
  return .unresolved a b

private def AdjacentEnd.usesRule5 : AdjacentEnd → Bool
  | .strict .. | .marked .. | .unresolved .. | .interchangeable .. => false
  | .pair _ | .face _ => true

private def AdjacentEnd.atoms : AdjacentEnd → Nat × Nat
  | .strict a b | .unresolved a b | .interchangeable a b => (a,b)
  | .pair x => (x.a,x.b)
  | .face f | .marked f _ => if f.longTail then (f.nearB,f.nearA) else (f.nearA,f.nearB)

private def AdjacentEnd.selection? (g : Geometry) : AdjacentEnd → Option (Option Bool)
  | .interchangeable .. => some none
  | .unresolved .. => none
  | .strict .. => some (some true)
  | .pair x => x.selection? g
  | .marked f mark => do
    let localHand ← readback? g [f.armA,f.armB,f.alkyl,f.hydrogen]
    let distal ← mark.hand? g
    return some (localHand == distal)
  | .face f => (readback? g [f.armA,f.armB,f.alkyl,f.hydrogen]).map fun h => some (h == .R)

private structure AdjacentFrame where
  p : Nat
  q : Nat
  l : AdjacentEnd
  r : AdjacentEnd

private def adjacentFrame? (m : RawMolecule) : Option AdjacentFrame := do
  let [db] := m.bonds.filter (fun b => b.kind == ParsedBondKind.double) | none
  let p := db.source
  let q := db.target
  guard (exocyclicAxis m p q)
  let l ← adjacentEnd? m p q
  let r ← adjacentEnd? m q p
  guard ((l matches .pair _ | .interchangeable ..) || (r matches .pair _ | .interchangeable ..))
  return ⟨p,q,l,r⟩

/-- A chain reversal preserving the two attachment hands rules out a descriptor
at either end. Otherwise each arm exchange reverses the measured pairing. -/
def pairedOutcome? (lp rp : Bool) (l r : Option (Option Bool)) (geometry : Option Bool) :
    Option StereoOutcome :=
  match l,r with
  | some none,_ | _,some none => some (.refused .notStereogenic)
  | some (some a),some (some b) => do
    let cis ← geometry
    AuthoritativeChemicalInput.aromaticCanonicalOrdinaryDoubleBondPlanarOutcome?
      lp rp (if xor cis (xor a b) then .seqcis else .seqtrans)
  | _,_ => none

theorem paired_parity (lp rp : Bool) (l r : Option (Option Bool)) (g : Option Bool) :
    pairedOutcome? lp rp (if lp then l.map (Option.map Bool.not) else l)
      (if rp then r.map (Option.map Bool.not) else r) g =
      (pairedOutcome? lp rp l r g).map reflectBondOutcome := by
  rcases l with _ | ⟨_ | ⟨a⟩⟩ <;> rcases r with _ | ⟨_ | ⟨b⟩⟩ <;>
    cases lp <;> cases rp <;> cases g <;> try rfl
  all_goals rename_i c; cases a <;> cases b <;> cases c <;> rfl

private def AdjacentFrame.outcome? (f : AdjacentFrame) (g : Geometry) :=
  pairedOutcome? f.l.usesRule5 f.r.usesRule5 (f.l.selection? g) (f.r.selection? g)
    (cisArm? g f.p f.q f.l.atoms.1 f.l.atoms.2 f.r.atoms.1 f.r.atoms.2)

private theorem AdjacentEnd.mirror_selection (e : AdjacentEnd) (g : Geometry) :
    e.selection? (mirror g) = if e.usesRule5 then (e.selection? g).map (Option.map Bool.not)
      else e.selection? g := by
  cases e with
  | strict | unresolved | interchangeable => rfl
  | pair x => exact RingPairedAxis.selection_mirror x g
  | marked f m =>
    simp only [AdjacentEnd.usesRule5,AdjacentEnd.selection?,PendantMark.hand?,
      LocalizedGenericMarkedRecalculation.readback_mirror,Bool.false_eq_true,↓reduceIte]
    cases readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] <;>
      cases readback? g [m.first,m.second,m.third,m.fourth] <;> try rfl
    rename_i a b
    cases a <;> cases b <;> rfl
  | face f =>
    simp only [AdjacentEnd.selection?,LocalizedGenericMarkedRecalculation.readback_mirror]
    cases readback? g [f.armA,f.armB,f.alkyl,f.hydrogen] with
    | none => rfl
    | some h => cases h <;> rfl

private theorem AdjacentFrame.mirror_outcome (f : AdjacentFrame) (g : Geometry) :
    f.outcome? (mirror g) = (f.outcome? g).map reflectBondOutcome := by
  simp only [AdjacentFrame.outcome?,AdjacentEnd.mirror_selection,cis_mirror,paired_parity]

/-- Read both CHMe marks again in the occurrence tree rooted at the opposite
ring centre. Only the exchange of the first two carbon ligands is possible
here. Both arms must exhibit the same exchange for Rule 4b to stay tied. -/
private def contextFlip? (m : RawMolecule) (path : List Nat) (atom : Nat) (frame : List Nat) :
    Option Bool := do
  let [x,y,z,h] := frame | none
  let order ← ([1,2,3,4] : List Nat).findSome? fun depth =>
    RingChemicalPriority.atomicOrder? m (path ++ [atom]) depth
  if order == frame then return false
  guard (order == [y,x,z,h])
  return true

private def adjacentCenter? (m : RawMolecule) (geom : Geometry) (p q : Nat)
    (f : RingFace) (marks : RingPairedAxis.Pair) :
    Option (Nat × Option RingNestedActivePair.Labels) := do
  let read := fun first => do
    let (path,last) ← trace? m m.atomCount p first
    guard (last == f.center)
    let prefixPath := [last] ++ path.reverse ++ [p,q]
    let x ← contextFlip? m prefixPath marks.a marks.left
    let y ← contextFlip? m prefixPath marks.b marks.right
    guard (x == y)
    return x
  let x ← read f.nearA
  let y ← read f.nearB
  guard (x == y)
  let some left ← marks.selection? geom | return (f.center,none)
  let (a,b) := if xor left x then (marks.a,marks.b) else (marks.b,marks.a)
  let h := pseudoRSOfRS (← hand? geom p q f (.alkyl a b))
  return (f.center,some (.pseudoasymmetric h,.pseudoasymmetric h))

private def AdjacentFrame.atomRow? (f : AdjacentFrame) (m : RawMolecule)
    (g : SpatialConfiguration) (root : Nat) : Option (Nat × Option RingNestedActivePair.Labels) := do
  let geom : Geometry := fun n => g.positions[n]?
  match f.l,f.r with
  | .face face,.pair marks | .marked face _,.pair marks =>
    if face.center == root then return ← adjacentCenter? m geom f.p f.q face marks
  | .pair marks,.face face | .pair marks,.marked face _ =>
    if face.center == root then return ← adjacentCenter? m geom f.q f.p face marks
  | .face face,.interchangeable .. | .marked face _,.interchangeable ..
  | .interchangeable ..,.face face | .interchangeable ..,.marked face _ =>
    if face.center == root then return (root,none)
  | _,_ => pure ()
  if repeatedAlkyl m root || ((m.writtenNeighbors root).length == 4 && plainRingAt m root) then
    return (root,none)
  row? m g root

def bondAt? (m : RawMolecule) (geom : Geometry) : Option StereoOutcome := do
  if let some fr := frame? m then
    return ← frameOutcome? geom fr.p fr.q fr.left.auxiliary fr.right.auxiliary
  if let some fr := markedFrame? m then
    let l ← fr.left.reference? geom false
    let r ← fr.right.reference? geom false
    return ← frameOutcome? geom fr.p fr.q l r
  let f ← adjacentFrame? m
  f.outcome? geom

/-- Read the unique exocyclic bond itself. A Rule-5 exchange at precisely one
end gives a reflection-variant seqCis/seqTrans descriptor. -/
def bond? (m : RawMolecule) (g : SpatialConfiguration) : Option StereoOutcome := do
  guard (supported m && g.positions.length == m.atomCount)
  bondAt? m (fun n => g.positions[n]?)

/-- End-to-end reflection law for the raw molecular bond endpoint, including
all undecided inputs and every pairing of simple or stereogenic branches. -/
theorem bond_reflection (m : RawMolecule) (g : SpatialConfiguration) :
    bond? m ⟨g.positions.map CartesianPoint3.reflectX⟩ = (bond? m g).map reflectBondOutcome := by
  let geom : Geometry := fun n => g.positions[n]?
  have coordinate : (fun n => (g.positions.map CartesianPoint3.reflectX)[n]?) = mirror geom := by
    funext n
    simp [geom,mirror]
  simp only [bond?,List.length_map,coordinate]
  change (do guard (supported m && g.positions.length == m.atomCount); bondAt? m (mirror geom)) =
    (do guard (supported m && g.positions.length == m.atomCount); bondAt? m geom).map reflectBondOutcome
  cases (supported m && g.positions.length == m.atomCount) with
  | false => rfl
  | true =>
    simp only [guard,if_pos,Option.pure_def,Option.bind_some,Option.bind_eq_bind]
    simp only [bondAt?,MarkedEnd.reference_mirror]
    cases frame? m with
    | some fr => simpa using frameOutcome_mirror geom fr.p fr.q fr.left.auxiliary fr.right.auxiliary
    | none =>
      cases markedFrame? m with
      | some fr =>
        cases fr.left.reference? geom false <;> cases fr.right.reference? geom false <;>
          simp_all [frameOutcome_mirror]
      | none =>
        cases adjacentFrame? m with
        | none => rfl
        | some f => simpa using f.mirror_outcome geom

end Exocyclic

/-- At the substituted carbon of a recognized ring, the graph already fixes
which two paths tie through constitution. Only their geometry remains. -/
def stereoRow? (m : RawMolecule) (g : SpatialConfiguration)
    (frame : Option Exocyclic.BondFrame) (root : Nat) : Option (Nat × Option RingNestedActivePair.Labels) := do
  if let some fr := frame then
    let geom : Geometry := fun n => g.positions[n]?
    if let .ring f := fr.left then
      if root == f.center then return (root,some (← Exocyclic.pair? geom fr.p fr.q f fr.right.atomAuxiliary))
    if let .ring f := fr.right then
      if root == f.center then return (root,some (← Exocyclic.pair? geom fr.q fr.p f fr.left.atomAuxiliary))
  if Exocyclic.repeatedAlkyl m root || ((m.writtenNeighbors root).length == 4 && Exocyclic.plainRingAt m root) then
    return (root,none)
  row? m g root

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (ids : List Nat) :
    Option RingGroupedReport.Report := do
  guard (supported m && g.positions.length == m.atomCount)
  if let some fr := Exocyclic.frame? m then return ← ids.mapM (stereoRow? m g (some fr))
  if let some fr := Exocyclic.markedFrame? m then return ← ids.mapM (fr.atomRow? m g)
  if let some fr := Exocyclic.adjacentFrame? m then return ← ids.mapM (fr.atomRow? m g)
  ids.mapM (stereoRow? m g (Exocyclic.ordinaryAtomFrame? m))

/-- The existing saturated-ring endpoint retains its full admission and semantics.
A written double bond selects the monoalkene calculation. -/
def combined? (m : RawMolecule) (g : SpatialConfiguration) (ids : List Nat) :=
  if m.bonds.any (fun b => b.kind == .double) then fromRaw? m g ids
  else RingHydrogenReport.fromRaw? m g ids

theorem single_bond_route {m : RawMolecule} (single : ∀ b ∈ m.bonds, b.kind = .single)
    (g : SpatialConfiguration) (ids : List Nat) :
    combined? m g ids = RingHydrogenReport.fromRaw? m g ids := by
  have h : ¬ ∃ b ∈ m.bonds, b.kind = .double := by
    rintro ⟨b,mem,d⟩
    simp [single b mem] at d
  simp [combined?,List.any_eq_true,h]

end TetraStereo.Engine.RingMonoalkeneReport
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.priority_sound
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.single_bond_route
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.assigned_certificate
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.refusal_iff
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.hand_mirror
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.bond_center
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.ring_hands_equal
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.auxiliary_bond_center
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.coupled_ring_parity
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.chain_priority
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.tail_priority_witness
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.opposite_center_parity
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.alkyl_window_complete
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.alkylShape_exact
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.markedReference_mirror
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.ringward_beats_linear
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.linear_order
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.strict_pendant_priority
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.paired_arm_cutoff
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.twin_fork_mirror
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.bond_reflection
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.tied_cyclic_bond
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.molecular_fork_crossing

assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.strictReferences_sound
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.strict_frame_geometry
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.paired_parity
assert_kernel_only TetraStereo.Engine.RingMonoalkeneReport.Exocyclic.interchangeableTrees_iff
