import TetraStereo.Engine.RingDonorDepth
import Lean.Data.Json

/-! Four oxiran-2-yl groups, in two constitutionally identical pairs on
CHF[CH(oxiran-2-yl)₂]₂. Seven independent frame inversions. -/
namespace RecursiveRingDonors
open TetraStereo.OneCenter TetraStereo.Engine
open RingAuxiliaryClosureChoice (Metric RootHand)

def molecule : RawMolecule := Id.run do
  let mut atoms := [AtomSpec.aliphatic .C,.aliphatic .F,.aliphatic .H]
  let mut bonds : List (Nat × Nat) := [(0,1),(0,2)]
  for a in [3,17] do
    atoms := atoms ++ [.aliphatic .C,.aliphatic .H]
    bonds := bonds ++ [(0,a),(a,a+1)]
    for b in [a+2,a+8] do
      atoms := atoms ++ [.aliphatic .C,.aliphatic .O,.aliphatic .C,.aliphatic .H,.aliphatic .H,.aliphatic .H]
      bonds := bonds ++ [(a,b),(b,b+1),(b+1,b+2),(b+2,b),(b,b+3),(b+2,b+4),(b+2,b+5)]
  return {atoms := atoms,bonds := bonds.map fun (a,b) => ⟨a,b,.single⟩}

def geometry (mask : Nat) : SpatialConfiguration :=
  let pairs := [(1,2),(5,11),(19,25),(6,8),(12,14),(20,22),(26,28)]
  ⟨(List.range molecule.atomCount).map fun i =>
    let t : ℚ := pairs.zipIdx.foldl (fun j ((a,b),bit) =>
      if !mask.testBit bit then j else if j == a then b else if j == b then a else j) i
    ⟨t,t*t/4,t*t*t/16⟩⟩

private inductive State where
  | uniform (h : RS)
  | mixed (h : PseudoRS)
  deriving DecidableEq, Repr

private def arm? (read : RingAlkeneDonors.Hands) (a : Nat) : Option State := do
  let b := a+2
  let c := a+8
  let l ← read [b+1,b+2,a,b+3]
  let r ← read [c+1,c+2,a,c+3]
  if l == r then return .uniform l
  let order := if l == .R then [0,b,c,a+1] else [0,c,b,a+1]
  return .mixed (pseudoRSOfRS (← read order))

private def expected? (read : RingAlkeneDonors.Hands) :
    Option (String × Option RingNestedActivePair.Labels) := do
  let left ← arm? read 3
  let right ← arm? read 17
  if left == right then return ("tie",none)
  let (rule,wins) := match left,right with
    | .uniform a,.uniform _ => ("5",a == RS.R)
    | .mixed _,.uniform _ => ("4a",true)
    | .uniform _,.mixed _ => ("4a",false)
    | .mixed a,.mixed _ => ("4c",a == PseudoRS.r)
  let h ← read (if wins then [1,3,17,2] else [1,17,3,2])
  if rule == "5" then
    let k := pseudoRSOfRS h
    return (rule,some (.pseudoasymmetric k,.pseudoasymmetric k))
  return (rule,some (.chiral h,.chiral h.swap))

private def letter : Option RingNestedActivePair.Labels → String
  | none => ""
  | some (.chiral .R,_) => "R"
  | some (.chiral .S,_) => "S"
  | some (.pseudoasymmetric .r,_) => "r"
  | some (.pseudoasymmetric .s,_) => "s"

/-- All four oxirane frames and both orders of the carriers at each of the
three carbons that can have two constitutionally equal ligands. -/
def frames : List (List Nat) :=
  [[6,7,3,8],[12,13,3,14],[20,21,17,22],[26,27,17,28],
   [0,5,11,4],[0,11,5,4],[0,19,25,18],[0,25,19,18],[1,3,17,2],[1,17,3,2]]

def certificate (swapped : Bool) (order : List Nat) : Option RS :=
  let signs : List RS := [.S,.R,.S,.R,if swapped then .S else .R,if swapped then .R else .S,.R,.S,.R,.S]
  if order ∈ frames then (frames.zip signs).lookup order else none

private theorem realizesCertificate (swapped : Bool) (i : Nat) (order : List Nat)
    (idx : frames[i]? = some order) :
    certificate swapped order = LocalizedGenericMarkedRecalculation.readback?
      (fun j => (geometry (if swapped then 42 else 40)).positions[j]?) order := by
  have bound : i < 10 := by
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp idx
    simpa [frames] using h
  interval_cases i <;> simp [frames] at idx <;> subst order <;> cases swapped <;> decide +kernel

/-- The independent seven-frame calculation changes from a full tie to
a Rule 4c decision. These are the same ten carrier readings passed to
the recursive raw reader in the replay. -/
theorem fork_prediction (swapped : Bool) :
    expected? (certificate swapped) =
      some (if swapped then ("4c",some (.chiral .R,.chiral .S)) else ("tie",none)) := by
  cases swapped <;> decide +kernel

section RawCertificate

/- The occurrence tree, constitutional tables and local frame certificates
are checked separately so the kernel can reuse each equation. -/

open RawMolecule RingDonorCentroid RingRecursiveDonors RingAuxiliaryClosureChoice
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingAuxiliaryClosureChoice.strictFrame? from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private RingRecursiveDonors.labelAt? RingRecursiveDonors.mark? from TetraStereo.Engine.RingRecursiveDonors

set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

private def visit (a : Nat) (past : List Nat) (cs : List CanonicalSourceTree := [])
    (tag : CanonicalNodeProvenance := .realAtom) : CanonicalSourceTree :=
  .node ⟨a,past.headD 0,a::past,tag⟩ (.ofList cs)

/-- The O-first and CH₂-first walks around the same three-membered ring
each end at a separate duplicate of its attachment at construction depth 2. -/
private def oxirane (a b : Nat) : CanonicalSourceTree := Id.run do
  let past := [b,a,0]
  let o := b+1
  let c := b+2
  let closure := fun path => visit b path [] (.ringDuplicate 2)
  let methylene := fun path first => visit c path [first,visit (b+4) (c::path),visit (b+5) (c::path)]
  let oxygenFirst := visit o past [methylene (o::past) (closure (c::o::past))]
  let carbonFirst := methylene past (visit o (c::past) [closure (o::c::past)])
  return visit b [a,0] [oxygenFirst,carbonFirst,visit (b+3) past]

private def forkH (a : Nat) := visit (a+1) [a,0]
private def fork (a : Nat) := visit a [0] [forkH a,oxirane a (a+2),oxirane a (a+8)]
private def view := visit 0 [] [visit 1 [0],visit 2 [0],fork 3,fork 17]

private theorem originalTree : RingAlkeneAuxiliary.coreTree? molecule 0 [] = some view := by decide +kernel
private def atRoot : Cursor := ⟨view,none⟩
private def atLeft := enterSide atRoot (fork 3)
private def atRight := enterSide atRoot (fork 17)
private def table (p : List Nat) (c : Cursor) := (keysAt? molecule 0 p .auxiliary view c).bind ranks?
private def rows (a b c d : Nat) : List RingAlkeneDonors.Ray :=
  [⟨a,3,some 0⟩,⟨b,0,some 1⟩,⟨c,1,some 2⟩,⟨d,1,some 3⟩]
private theorem rootTable : table [] atRoot = some (rows 1 2 3 17) := by decide +kernel
private theorem leftTable : table [3] atLeft = some (rows 0 4 5 11) := by decide +kernel
private theorem rightTable : table [17] atRight = some (rows 0 18 19 25) := by decide +kernel
private def frame (t : CanonicalSourceTree) := RingAuxiliaryClosureChoice.strictFrame? molecule view 0 .withheld (RingAlkeneAuxiliary.source t)
private theorem leftFork : frame (fork 3) = none := by decide +kernel
private theorem rightFork : frame (fork 17) = none := by decide +kernel
private theorem strict5 : frame (oxirane 3 5) = some (.fixed [6,7,3,8]) := by decide +kernel
private theorem strict11 : frame (oxirane 3 11) = some (.fixed [12,13,3,14]) := by decide +kernel
private theorem strict19 : frame (oxirane 17 19) = some (.fixed [20,21,17,22]) := by decide +kernel
private theorem strict25 : frame (oxirane 17 25) = some (.fixed [26,27,17,28]) := by decide +kernel

private theorem admission : (RingAlkeneConfiguration.supported molecule && molecule.bonds.all (·.kind == ParsedBondKind.single)) = true := by decide +kernel

private theorem from_cursor {m root path metric mode view c read}
    (ok : (RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single)) = true)
    (tree : RingAlkeneAuxiliary.coreTree? m root [] = some view)
    (loc : RingTwoSidedDonors.follow? path ⟨view,none⟩ = some c) :
    RingRecursiveDonors.fromHands? m read root path metric mode =
      RingRecursiveDonors.labelAt? m root path metric view c read
        (fun _ s => RingRecursiveDonors.mark? m root metric mode view read (2*m.atomCount+3) (enterSide c s)) := by
  simp [RingRecursiveDonors.fromHands?,ok,guard,tree,loc]
private theorem stagedAt (swapped : Bool) :
    RingRecursiveDonors.fromHands? molecule (certificate swapped) 0 [] .auxiliary .withheld =
      RingRecursiveDonors.labelAt? molecule 0 [] .auxiliary view atRoot (certificate swapped)
        (fun _ s => RingRecursiveDonors.mark? molecule 0 .auxiliary .withheld view (certificate swapped) 65 (enterSide atRoot s)) :=
  from_cursor admission originalTree rfl

open private RingRecursiveDonors.Marked RingRecursiveDonors.Marked.node RingRecursiveDonors.profileIn?
  RingRecursiveDonors.Ranked.profile from TetraStereo.Engine.RingRecursiveDonors
open private RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingAlkeneDonors.Site.labels? RingAlkeneDonors.packProfile from TetraStereo.Engine.RingAlkeneDonors
open private RingTwoSidedDonors.needsProfile from TetraStereo.Engine.RingTwoSidedDonors

private abbrev Mark := RingRecursiveDonors.Marked
private abbrev Lab := Option RingNestedActivePair.Labels

/-- The candidate occurrence labels. Below, each is recovered from its
physical carrier order and the raw reader. -/
private def sign (swapped : Bool) (n : CanonicalBranchNode) : Lab := Id.run do
  if n.forcedLeaf then return none
  if n.atom == 3 || n.atom == 17 then
    let h := if n.atom == 3 && swapped then PseudoRS.r else PseudoRS.s
    return some (.pseudoasymmetric h,.pseudoasymmetric h)
  if n.atom == 5 || n.atom == 19 then return some (.chiral .S,.chiral .R)
  if n.atom == 11 || n.atom == 25 then return some (.chiral .R,.chiral .S)
  return none

private def picture (swapped : Bool) : Nat → CanonicalSourceTree → Mark
  | 0,t => RingRecursiveDonors.Marked.node (RingAlkeneAuxiliary.source t) none []
  | fuel+1,t => RingRecursiveDonors.Marked.node (RingAlkeneAuxiliary.source t) (sign swapped (RingAlkeneAuxiliary.source t))
      ((RingAlkeneAuxiliary.children t).map (picture swapped fuel))
private abbrev markAt (s : Bool) (d : Nat) (c : Cursor) :=
  RingRecursiveDonors.mark? molecule 0 .auxiliary .withheld view (certificate s) d c

private theorem mark_fixed {m root metric mode view read d c cs site label}
    (kids : (RingAlkeneAuxiliary.children c.tree).mapM
      (fun u => RingRecursiveDonors.mark? m root metric mode view read d (c.enter u)) = some cs)
    (strict : RingAuxiliaryClosureChoice.strictFrame? m view root mode (RingAlkeneAuxiliary.source c.tree) = some site)
    (observed : RingAlkeneDonors.Site.labels? read [] site = some label) :
    RingRecursiveDonors.mark? m root metric mode view read (d+1) c =
      some (RingRecursiveDonors.Marked.node (RingAlkeneAuxiliary.source c.tree) label cs) := by
  simp only [RingRecursiveDonors.mark?,kids,strict,observed,bind,pure,Option.bind_some]

private theorem mark4 (s : Bool) : markAt s 64 (atLeft.enter (forkH 3)) = some (picture s 64 (forkH 3)) := by
  apply mark_fixed (site := .absent)
  · cases s <;> rfl
  · decide +kernel
  · cases s <;> decide +kernel

private theorem mark5 (s : Bool) : markAt s 64 (atLeft.enter (oxirane 3 5)) = some (picture s 64 (oxirane 3 5)) := by
  apply mark_fixed (site := .fixed [6,7,3,8])
  · cases s <;> rfl
  · exact strict5
  · cases s <;> decide +kernel

private theorem mark11 (s : Bool) : markAt s 64 (atLeft.enter (oxirane 3 11)) = some (picture s 64 (oxirane 3 11)) := by
  apply mark_fixed (site := .fixed [12,13,3,14])
  · cases s <;> rfl
  · exact strict11
  · cases s <;> decide +kernel

private theorem mark18 (s : Bool) : markAt s 64 (atRight.enter (forkH 17)) = some (picture s 64 (forkH 17)) := by
  apply mark_fixed (site := .absent)
  · cases s <;> rfl
  · decide +kernel
  · cases s <;> decide +kernel

private theorem mark19 (s : Bool) : markAt s 64 (atRight.enter (oxirane 17 19)) = some (picture s 64 (oxirane 17 19)) := by
  apply mark_fixed (site := .fixed [20,21,17,22])
  · cases s <;> rfl
  · exact strict19
  · cases s <;> decide +kernel

private theorem mark25 (s : Bool) : markAt s 64 (atRight.enter (oxirane 17 25)) = some (picture s 64 (oxirane 17 25)) := by
  apply mark_fixed (site := .fixed [26,27,17,28])
  · cases s <;> rfl
  · exact strict25
  · cases s <;> decide +kernel

/-- Evaluate the two requested profiles with the same ranks and blank slots
as the production tetrahedral comparison. -/
private def pair? (m : RawMolecule) (dist : Nat → CanonicalBranchNode → Option Nat)
    (read : RingAlkeneDonors.Hands) (rays : List RingAlkeneDonors.Ray) (x y : Mark) : Option Lab := do
  let a ← RingRecursiveDonors.profileIn? m dist (2*m.atomCount+3) 1 x
  let b ← RingRecursiveDonors.profileIn? m dist (2*m.atomCount+3) 1 y
  let blank := RingAlkeneDonors.packProfile 0 0 [] none
  RingAlkeneDonors.Site.labels? read [blank,blank,RingRecursiveDonors.Ranked.profile a 0 0,
    RingRecursiveDonors.Ranked.profile b 0 0] (.dependent rays)

private theorem two_requested {m root path metric view c read arm rs e h l r x y}
    (built : (keysAt? m root path metric view c).bind ranks? = some rs) (sides : c.sides = [e,h,l,r])
    (n0 : RingTwoSidedDonors.needsProfile rs 0 = false) (n1 : RingTwoSidedDonors.needsProfile rs 1 = false)
    (n2 : RingTwoSidedDonors.needsProfile rs 2 = true) (n3 : RingTwoSidedDonors.needsProfile rs 3 = true)
    (left : arm 2 l = some x) (right : arm 3 r = some y) :
    RingRecursiveDonors.labelAt? m root path metric view c read arm =
      pair? m (distance? metric view (RingAlkeneAuxiliary.source c.tree).history) read rs x y := by
  obtain ⟨ks,keys,rank⟩ := Option.bind_eq_some_iff.mp built
  unfold RingRecursiveDonors.labelAt? pair?
  simp only [keys,bind,Option.bind_some,rank,sides]
  generalize dEq : distance? metric view (RingAlkeneAuxiliary.source c.tree).history = d
  generalize fEq : 2*m.atomCount+3 = f
  generalize bEq : RingAlkeneDonors.packProfile 0 0 [] none = blank
  simp [List.zipIdx,List.mapM_cons,List.mapM_nil,n0,n1,n2,n3,left,right,bind,pure,
    Option.bind_assoc]

private theorem leftForkComparison (s : Bool) :
    pair? molecule (distance? .auxiliary view [3,0]) (certificate s) (rows 0 4 5 11)
      (picture s 64 (oxirane 3 5)) (picture s 64 (oxirane 3 11)) =
      some (sign s (RingAlkeneAuxiliary.source (fork 3))) := by cases s <;> decide +kernel

private theorem rightForkComparison (s : Bool) :
    pair? molecule (distance? .auxiliary view [17,0]) (certificate s) (rows 0 18 19 25)
      (picture s 64 (oxirane 17 19)) (picture s 64 (oxirane 17 25)) =
      some (sign s (RingAlkeneAuxiliary.source (fork 17))) := by cases s <;> decide +kernel

private theorem centralComparison (s : Bool) :
    pair? molecule (distance? .auxiliary view [0]) (certificate s) (rows 1 2 3 17)
      (picture s 65 (fork 3)) (picture s 65 (fork 17)) =
      some (if s then some (.chiral .R,.chiral .S) else none) := by cases s <;> decide +kernel

private theorem mark_dependent {m root metric mode view read d c cs label}
    (kids : (RingAlkeneAuxiliary.children c.tree).mapM
      (fun u => RingRecursiveDonors.mark? m root metric mode view read d (c.enter u)) = some cs)
    (strict : RingAuxiliaryClosureChoice.strictFrame? m view root mode (RingAlkeneAuxiliary.source c.tree) = none)
    (observed : RingRecursiveDonors.labelAt? m root (RingAlkeneAuxiliary.source c.tree).history.reverse.tail metric view c read
      (fun i _ => ((c.back.toList.map fun _ => none) ++ cs.map some)[i]?.join) = some label) :
    RingRecursiveDonors.mark? m root metric mode view read (d+1) c =
      some (RingRecursiveDonors.Marked.node (RingAlkeneAuxiliary.source c.tree) label cs) := by
  simp only [RingRecursiveDonors.mark?,kids,strict,observed,bind,pure,Option.bind_some]

private theorem leftMethineMarked (s : Bool) : markAt s 65 atLeft = some (picture s 65 (fork 3)) := by
  apply mark_dependent
  · change List.mapM (fun u => markAt s 64 (atLeft.enter u)) [(forkH 3),(oxirane 3 5),(oxirane 3 11)] = _
    simp only [List.mapM_cons,mark4,mark5,mark11,List.mapM_nil,bind,pure,Option.bind_some]
    rfl
  · exact leftFork
  · let arms : Nat → CanonicalSourceTree → Option Mark := fun i _ =>
      [none,some (picture s 64 (forkH 3)),some (picture s 64 (oxirane 3 5)),some (picture s 64 (oxirane 3 11))][i]?.join
    change RingRecursiveDonors.labelAt? molecule 0 [3] .auxiliary view atLeft (certificate s) arms = _
    exact (two_requested (arm := arms) leftTable (by rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (x := picture s 64 (oxirane 3 5)) (y := picture s 64 (oxirane 3 11)) (by rfl) (by rfl)).trans (leftForkComparison s)

private theorem rightMethineMarked (s : Bool) : markAt s 65 atRight = some (picture s 65 (fork 17)) := by
  apply mark_dependent
  · change List.mapM (fun u => markAt s 64 (atRight.enter u)) [(forkH 17),(oxirane 17 19),(oxirane 17 25)] = _
    simp only [List.mapM_cons,mark18,mark19,mark25,List.mapM_nil,bind,pure,Option.bind_some]
    rfl
  · exact rightFork
  · let arms : Nat → CanonicalSourceTree → Option Mark := fun i _ =>
      [none,some (picture s 64 (forkH 17)),some (picture s 64 (oxirane 17 19)),some (picture s 64 (oxirane 17 25))][i]?.join
    change RingRecursiveDonors.labelAt? molecule 0 [17] .auxiliary view atRight (certificate s) arms = _
    exact (two_requested (arm := arms) rightTable (by rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (x := picture s 64 (oxirane 17 19)) (y := picture s 64 (oxirane 17 25)) (by rfl) (by rfl)).trans (rightForkComparison s)

/-- On the actual written graph, the two partial ten-order tables suffice
to evaluate all nested donors and the central carbon. -/
theorem raw_fork_certificate (s : Bool) : RingRecursiveDonors.fromHands? molecule (certificate s) 0 [] .auxiliary .withheld =
    some (if s then some (.chiral .R,.chiral .S) else none) := by
  rw [stagedAt,two_requested rootTable (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (leftMethineMarked s) (rightMethineMarked s)]
  exact centralComparison s
assert_kernel_only raw_fork_certificate

private theorem select_from_rank {m root v c metric atom side rs i}
    (ranked : (keysAt? m root (RingAlkeneAuxiliary.source c.tree).history.reverse.tail metric v c).bind ranks? = some rs)
    (chosen : c.sides.zipIdx.filter (fun (t,j) => !(RingAlkeneAuxiliary.source t).forcedLeaf &&
      (RingAlkeneAuxiliary.source t).atom == atom && RingTwoSidedDonors.needsProfile rs j) = [(side,i)]) :
    RingDonorDepth.select? m root v c metric atom = some side := by
  obtain ⟨ks,keys,rank⟩ := Option.bind_eq_some_iff.mp ranked
  simp only [RingDonorDepth.select?,keys,bind,Option.bind_some,rank,chosen,pure]

/-- Two successive requests attain the exponential bound on the actual
four-ring molecular digraph, down to a twelve-occurrence oxirane. -/
theorem sharp_two_requests :
    RingDonorDepth.counts? molecule 0 [] .auxiliary .withheld 3 [⟨[],5⟩] = some (55,12) := by
  have outer : RingDonorDepth.select? molecule 0 view atRoot .auxiliary 3 = some (fork 3) :=
    select_from_rank (i := 2) rootTable (by decide +kernel)
  have inner : RingDonorDepth.select? molecule 0 view atLeft .auxiliary 5 = some (oxirane 3 5) :=
    select_from_rank (i := 2) leftTable (by decide +kernel)
  have skip : RingAuxiliaryClosureChoice.strictFrame? molecule view 0 .withheld
      (RingAlkeneAuxiliary.source atLeft.tree) = none := leftFork
  unfold RingDonorDepth.counts?
  simp only [admission,guard,if_true,pure,bind,Option.bind_some,originalTree,RingTwoSidedDonors.follow?]
  change (RingDonorDepth.lastSide? molecule 0 .auxiliary .withheld view atRoot 3 [⟨[],5⟩]).bind _ = _
  simp only [RingDonorDepth.lastSide?,outer,bind,Option.bind_some,RingTwoSidedDonors.follow?]
  change (do guard ((RingAuxiliaryClosureChoice.strictFrame? molecule view 0 .withheld
    (RingAlkeneAuxiliary.source atLeft.tree)).isNone); RingDonorDepth.select? molecule 0 view atLeft .auxiliary 5).bind _ = _
  simp only [skip,Option.isNone_none,guard,if_true,pure,bind,Option.bind_some,inner]
  rfl

assert_kernel_only sharp_two_requests

end RawCertificate

/-- On every geometry with these measured carrier hands, exchanging the
left fork changes the central carbon from unassigned to R. -/
theorem central_fork_change (swapped : Bool) (g : SpatialConfiguration)
    (same : ∀ order ∈ frames, LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) order =
      LocalizedGenericMarkedRecalculation.readback?
        (fun i => (geometry (if swapped then 42 else 40)).positions[i]?) order) :
    RingRecursiveDonors.fromRaw? molecule g 0 [] .auxiliary .withheld =
      some (if swapped then some (.chiral .R,.chiral .S) else none) := by
  apply RingRecursiveDonors.fromHands_extends _ _ _ _ _ _ _ (raw_fork_certificate swapped)
  intro order h hit
  have mem : order ∈ frames := by
    by_contra missing
    simp [certificate,missing] at hit
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
  exact (same order mem).trans ((realizesCertificate swapped i order idx).symm.trans hit)

assert_kernel_only fork_prediction
assert_kernel_only central_fork_change

open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingRecursiveDonors.mark? RingRecursiveDonors.profileIn? RingRecursiveDonors.Ranked.profile from TetraStereo.Engine.RingRecursiveDonors

open private RingRecursiveDonors.Marked from TetraStereo.Engine.RingRecursiveDonors

private def armAt? (v : RawMolecule.CanonicalSourceTree) (read : RingAlkeneDonors.Hands)
    (atom : Nat) : Option RingRecursiveDonors.Marked := do
  let [side] := (RingAlkeneAuxiliary.children v).filter (fun t => (RingAlkeneAuxiliary.source t).atom == atom) | none
  RingRecursiveDonors.mark? molecule 0 .auxiliary .withheld v read (2*molecule.atomCount+3)
    (RingRecursiveDonors.enterSide ⟨v,none⟩ side)

private def ruleOf? (v : RawMolecule.CanonicalSourceTree) (l r : RingRecursiveDonors.Marked) : Option String := do
  let dist := RingAuxiliaryClosureChoice.distance? .auxiliary v (RingAlkeneAuxiliary.source v).history
  let profile (tree : RingRecursiveDonors.Marked) := do
    let ranked ← RingRecursiveDonors.profileIn? molecule dist (2*molecule.atomCount+3) 1 tree
    return RingRecursiveDonors.Ranked.profile ranked 0 0
  let result ← RingRetainedStereoDecision.decide? (← profile l) (← profile r) false
  return match result.rule with
    | none => "tie"
    | some .unit => "4a"
    | some .likePair => "4b"
    | some .lower => "4c"
    | some .fixedPair => "5"

/-- Observe the first signed stereo comparison on the two profiles
supplied to the central tetrahedron, before assigning a letter. -/
def firstRule? (read : RingAlkeneDonors.Hands) : Option String := do
  let v ← RingAlkeneAuxiliary.coreTree? molecule 0 []
  ruleOf? v (← armAt? v read 3) (← armAt? v read 17)

private theorem armAt_of_unique {v atom side read t}
    (found : (RingAlkeneAuxiliary.children v).filter (fun x => (RingAlkeneAuxiliary.source x).atom == atom) = [side])
    (marked : RingRecursiveDonors.mark? molecule 0 .auxiliary .withheld v read (2*molecule.atomCount+3)
      (RingRecursiveDonors.enterSide ⟨v,none⟩ side) = some t) : armAt? v read atom = some t := by
  simp [armAt?,found,marked]

open private RingRecursiveDonors.mark_extends from TetraStereo.Engine.RingRecursiveDonors

set_option maxRecDepth 131072 in
set_option maxHeartbeats 16000000 in
/-- Every completion of the ten carrier hands gives the same first
decision on the actual profiles of the two central carbon ligands. -/
theorem central_first_rule (swapped : Bool) (read : RingAlkeneDonors.Hands)
    (realizes : ∀ a b, certificate swapped a = some b → read a = some b) :
    firstRule? read = some (if swapped then "4c" else "tie") := by
  have left := RingRecursiveDonors.mark_extends molecule 0 .auxiliary .withheld view realizes
    65 atLeft _ (leftMethineMarked swapped)
  have right := RingRecursiveDonors.mark_extends molecule 0 .auxiliary .withheld view realizes
    65 atRight _ (rightMethineMarked swapped)
  have l := armAt_of_unique (atom := 3) (side := fork 3) (by decide +kernel) left
  have r := armAt_of_unique (atom := 17) (side := fork 17) (by decide +kernel) right
  simp only [firstRule?,originalTree,bind,Option.bind_some,l,r]
  cases swapped <;> decide +kernel

assert_kernel_only central_first_rule

private def exportRow (mask : Nat) (rule : String) (g : SpatialConfiguration) (expected : Option RingNestedActivePair.Labels) : IO Unit := do
  let atoms := molecule.atoms.map fun x => match x.element with
    | .C => "C" | .H => "H" | .F => "F" | .O => "O" | _ => "?"
  let xyz := g.positions.map fun p => [(16*p.x).num,(16*p.y).num,(16*p.z).num]
  IO.println (Lean.Json.mkObj [("key",Lean.toJson mask),("atoms",Lean.toJson atoms),
    ("bonds",Lean.toJson (molecule.bonds.map fun e => [e.source,e.target])),
    ("rule",Lean.toJson rule),("points16",Lean.toJson xyz),("expected",Lean.toJson (letter expected))]).compress

def run (masks : List Nat) (exportModels : Bool) : IO Unit := do
  for metric in [Metric.construction,.auxiliary] do
    for mode in [RootHand.withheld,.measured] do
      unless (RingAuxiliaryClosureChoice.plan? molecule 0 [] metric mode).isNone do
        throw (IO.userError "the strict nested reader unexpectedly accepted the fixture")
  for swapped in [false,true] do
    let out : Option RingNestedActivePair.Labels := if swapped then some (.chiral .R,.chiral .S) else none
    unless RingRecursiveDonors.fromHands? molecule (certificate swapped) 0 [] .auxiliary .withheld == some out do
      throw (IO.userError s!"ten-frame certificate failed, fork exchanged = {swapped}")
  for mask in masks do
    let g := geometry mask
    let read := LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
    let some (rule,result) := expected? read | throw (IO.userError "degenerate frame")
    for metric in [Metric.construction,.auxiliary] do
      for mode in [RootHand.withheld,.measured] do
        let actual := RingRecursiveDonors.fromRaw? molecule g 0 [] metric mode
        unless actual == some result do
          throw (IO.userError s!"mask {mask}, {repr metric}, {repr mode}, predicted {repr result} under {rule}, got {repr actual}")
    let some stage := firstRule? read | throw (IO.userError "first rule unavailable")
    unless stage == rule do throw (IO.userError s!"mask {mask}: expected {rule}, observed {stage}")
    if exportModels then exportRow mask stage g result
    else IO.println s!"{mask} {rule} [{letter result}]"

end RecursiveRingDonors

def main (args : List String) : IO Unit :=
  RecursiveRingDonors.run (if args == ["--quick"] then [0,1,8,24,40,42,120] else List.range 128)
    (args == ["--export"])
