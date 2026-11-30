import TetraStereo.Engine.RingChemicalPriority
import TetraStereo.OneCenter.CIPBlueBookConformance

/-! A methine between one alkene ring and two antipodally methylated carbon
rings. Read the fork in the physical, bond-rooted and distal-rooted digraphs.
All three rings may have independent even sizes. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingCyclicPendant
open OneCenter CertifiedLocalizedCIPInput
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)

structure Profile where
  length : Nat
  terminal : List Nat
  deriving DecidableEq, Repr

private def middle := [6,1,1,6,1,1]
def alkene (n : Nat) : Profile := ⟨n,[6,6,6,6,6,6]⟩
def intact (n : Nat) : Profile := ⟨n,[6,6,1,6,6,1]⟩
def cut (n : Nat) : Profile := ⟨n,[6,6,1,0,0,0]⟩

/-- The tied root carbon and its C,C,H children are common to all three
ligands. Below them the two carbon child groups stay in separate blocks.
The hydrogens have no descendants and their equal empty slots can be dropped. -/
def Profile.word (p : Profile) (later : List (List Nat)) :=
  List.replicate p.length middle ++ p.terminal :: later

/-- Rule 1a first differences for arbitrary continuations. If the alkene is
reached first it beats another CH₂. At equal depth its C,C,C beats C,C,H.
Within the two side rings a real C,C,H beats the ring duplicate's zeros. -/
theorem closure_priority (k n : Nat) (le : k ≤ n) (a b c : List (List Nat)) :
    compare ((alkene k).word a) ((intact n).word b) = .gt ∧
    compare ((intact n).word b) ((cut n).word c) = .gt := by
  have tail (j : Nat) : compare ((intact j).word b) ((cut j).word c) = .gt := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  refine ⟨?_,tail n⟩
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih => cases n with
    | zero => omega
    | succ n => exact ih n (by omega)

/-- At the double-bond unit the edge across the two foci is internal.
The real endpoint on the returning arm supplies C,C,0 and the ring
duplicate on the other arm supplies three zeros. -/
def bondCore (n : Nat) : Profile := ⟨n,[6,6,0,0,0,0]⟩

/-- The first non-methylene sphere decides. A shorter run wins since
each allowed terminal block ranks above a pair of methylenes. -/
def Profile.priority (x y : Profile) : Ordering :=
  (compare y.length x.length).then (compare x.terminal y.terminal)

theorem profile_priority_exact (x y : Profile) (hx : compare x.terminal middle = .gt)
    (hy : compare middle y.terminal = .lt) (strict : x.priority y ≠ .eq)
    (laterX laterY : List (List Nat)) :
    compare (x.word laterX) (y.word laterY) = x.priority y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  change (compare a middle) = .gt at hx
  change (compare middle b) = .lt at hy
  change (compare j i).then (compare a b) ≠ .eq at strict
  change compare (List.replicate i middle ++ a :: laterX)
    (List.replicate j middle ++ b :: laterY) = (compare j i).then (compare a b)
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      change List.compareLex compare (a :: laterX) (b :: laterY) = _
      rw [List.compareLex_cons_cons]
      cases h : compare a b <;> simp_all
    | succ j =>
      change List.compareLex compare (a :: laterX) (middle :: _) = .gt
      rw [List.compareLex_cons_cons,hx]
      rfl
  | succ i ih =>
    cases j with
    | zero =>
      change List.compareLex compare (middle :: _) (b :: laterY) = .lt
      rw [List.compareLex_cons_cons,hy]
      rfl
    | succ j =>
      have same : compare (j+1) (i+1) = compare j i := by simp [Nat.compare_eq_ite_lt]
      rw [same] at strict ⊢
      exact ih j strict

/-- At a given side-ring length, removing the internal axis edge reverses
the fork comparison precisely at equal length. This singles out the
crossings which reverse the auxiliary used to read the bond. -/
theorem core_crossing (k n : Nat) :
    (alkene k).priority (intact n) = (if k ≤ n then .gt else .lt) ∧
    (bondCore k).priority (intact n) = (if k < n then .gt else .lt) := by
  rcases Nat.lt_trichotomy k n with h | rfl | h
  · simp [Profile.priority,alkene,bondCore,intact,Nat.compare_eq_ite_lt,h,Nat.le_of_lt h,Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · constructor <;> simp [Profile.priority,alkene,bondCore,intact] <;> rfl
  · simp [Profile.priority,alkene,bondCore,intact,Nat.compare_eq_ite_lt,h,Nat.not_le_of_lt h,Nat.not_lt_of_ge (Nat.le_of_lt h)]

/-- A central ring longer than two equal side rings moves below both,
preserving the parity of the physical fork frame for the distal readback. -/
theorem longer_central_priority (k n : Nat) (h : n < k) (a b c : List (List Nat)) :
    compare ((intact n).word b) ((cut n).word c) = .gt ∧
    compare ((cut n).word c) ((alkene k).word a) = .gt := by
  refine ⟨(closure_priority n n (by omega) a b c).2,?_⟩
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih => cases k with | zero => omega | succ k => exact ih k (by omega)

/-- Sort the three physical carbon ligands by first difference. Hydrogen
is last. A residual tie is left to the stereochemical comparison. -/
def profileOrder? (main left right hydrogen : Nat) (x y z : Profile) : Option (List Nat) := do
  let rows := [(x,main),(y,left),(z,right)]
  let sorted := rows.insertionSort fun a b => a.1.priority b.1 != .lt
  guard (sorted.Pairwise fun a b => a.1.priority b.1 = .gt)
  return sorted.map Prod.snd ++ [hydrogen]

/-- For constitutionally distinct side rings listed in increasing length,
the bond-rooted fork reverses its physical hand exactly at a length crossing.
This includes every coordinate table and arbitrary positive ring lengths. -/
theorem fork_hand_crossing (g : Geometry) (a b c h k s l : Nat) (sl : s < l) :
    ((profileOrder? a b c h (bondCore k) (intact s) (intact l)).bind (readback? g)) =
    (let physical := (profileOrder? a b c h (alkene k) (intact s) (intact l)).bind (readback? g)
     if k = s ∨ k = l then physical.map RS.swap else physical) := by
  have clt (i j : Nat) (lt : i < j) : compare i j = .lt := compare_lt_iff_lt.mpr lt
  have cgt (i j : Nat) (lt : j < i) : compare i j = .gt := compare_gt_iff_gt.mpr lt
  have free : compare (alkene 0).terminal (intact 0).terminal = .gt := rfl
  have axis : compare (bondCore 0).terminal (intact 0).terminal = .lt := rfl
  have axisRev : compare (intact 0).terminal (bondCore 0).terminal = .gt := rfl
  simp only [alkene,intact,bondCore] at free axis axisRev
  rcases Nat.lt_trichotomy k s with ks | rfl | sk
  · have kl := Nat.lt_trans ks sl
    simp [profileOrder?,Profile.priority,alkene,intact,bondCore,cgt _ _ ks,cgt _ _ sl,
      cgt _ _ kl,Nat.ne_of_lt ks,Nat.ne_of_lt kl]
  · simp [profileOrder?,Profile.priority,alkene,intact,bondCore,cgt _ _ sl,free,axis,axisRev]
    exact LocalizedMarkedTerminalGaugeSwap.readback_swap12 g a b c h
  · rcases Nat.lt_trichotomy k l with kl | rfl | lk
    · simp [profileOrder?,Profile.priority,alkene,intact,bondCore,clt _ _ sk,cgt _ _ sk,
        cgt _ _ sl,cgt _ _ kl,Nat.ne_of_gt sk,Nat.ne_of_lt kl]
    · simp [profileOrder?,Profile.priority,alkene,intact,bondCore,clt _ _ sl,cgt _ _ sl,
        free,axis,axisRev]
      exact LocalizedMarkedTerminalGaugeSwap.readback_swap23 g b a c h
    · simp [profileOrder?,Profile.priority,alkene,intact,bondCore,clt _ _ sk,cgt _ _ sk,
        cgt _ _ sl,clt _ _ lk,cgt _ _ lk,Nat.ne_of_gt sk,Nat.ne_of_gt lk]

private def childNumbers (m : RawMolecule) (cs : List CanonicalRerootCursor) :=
  (cs.map fun c => m.atomZAt c.node.atom).insertionSort (· ≥ ·)

/-- Read one carbon line in the retained, rerooted tree. Only an actual
ring-duplicate occurrence supplies the all-phantom terminal triple. -/
private def leg? (m : RawMolecule) (axisPartner : Option Nat) : Nat → CanonicalRerootCursor → Option Profile
  | 0, _ => none
  | fuel+1,c => do
    guard (m.atomZAt c.node.atom == 6)
    match c.node.provenance with
    | .ringDuplicate _ => return ⟨0,[0,0,0]⟩
    | .realAtom =>
      let cs := c.children m
      if let some partner := axisPartner then
        if c.node == canonicalCenterRoot c.node.atom then
          let inside := fun (u : CanonicalRerootCursor) =>
            u.node.atom == partner && u.node.provenance == .realAtom
          guard (m.bondOrder c.node.atom partner == 2 && (cs.filter inside).length == 1 && cs.length == 3)
          return ⟨0,childNumbers m (cs.filter fun u => !(inside u)) ++ [0]⟩
      let zs := childNumbers m cs
      guard (zs.length == 3)
      if zs != [6,1,1] then return ⟨0,zs⟩
      let next ← cs.find? fun u => m.atomZAt u.node.atom == 6
      let p ← leg? m axisPartner fuel next
      return { p with length := p.length+1 }
    | _ => none

private def profile? (m : RawMolecule) (axisPartner : Option Nat) (c : CanonicalRerootCursor) : Option Profile := do
  let cs := c.children m
  guard (childNumbers m cs == [6,6,1])
  let [a,b] := cs.filter fun u => m.atomZAt u.node.atom == 6 | none
  let x ← leg? m axisPartner m.atomCount a
  let y ← leg? m axisPartner m.atomCount b
  guard (x.length == y.length)
  return ⟨x.length, if x.terminal ≥ y.terminal then x.terminal ++ y.terminal
    else y.terminal ++ x.terminal⟩

/-- Traverse the actual root-to-fork occurrence and read its three physical
carbon ligands, including the edge back toward the original root. -/
def forkProfilesAt? (m : RawMolecule) (axisPartner : Option Nat) (path : List Nat) (main other entered : Nat) :
    Option (Profile × Profile × Profile) := do
  let focus ← RingChemicalPriority.occurrence? m path
  let cs := occurrenceLigandCursors m focus
  guard (childNumbers m cs == [6,6,6,1])
  let read := fun i => do
    let c ← cs.find? fun u => u.node.atom == i
    profile? m axisPartner c
  return (← read main, ← read other, ← read entered)

def forkProfiles? (m : RawMolecule) := forkProfilesAt? m none

def verifiedPath (m : RawMolecule) (path : List Nat) (main other entered k n : Nat) : Bool :=
  decide (k ≤ n) && forkProfiles? m path main other entered == some (alkene k,intact n,cut n)

/-- Successful recognition certifies the strict comparison on the three
molecular profiles it actually read, independently of all deeper spheres. -/
theorem verifiedPath_priority {m : RawMolecule} {path : List Nat} {main other entered k n : Nat}
    (ok : verifiedPath m path main other entered k n = true) :
    ∃ x y z, forkProfiles? m path main other entered = some (x,y,z) ∧
      ∀ a b c, compare (x.word a) (y.word b) = .gt ∧ compare (y.word b) (z.word c) = .gt := by
  obtain ⟨le,read⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,_,_,beq_iff_eq.mp read,closure_priority k n (of_decide_eq_true le)⟩

structure SideRing where
  entry : Nat
  distal : Nat
  nearA : Nat
  nearB : Nat
  farA : Nat
  farB : Nat
  entryH : Nat
  methyl : Nat
  distalH : Nat

structure Fork where
  center : Nat
  main : Nat
  hydrogen : Nat
  left : SideRing
  right : SideRing

private def SideRing.nearHand? (s : SideRing) (g : Geometry) (fork : Nat) :=
  readback? g [s.nearA,s.nearB,fork,s.entryH]

private def SideRing.farHand? (s : SideRing) (g : Geometry) :=
  readback? g [s.farA,s.farB,s.methyl,s.distalH]

/-- At the attachment, opposite occurrences of the distal CH supply R₀ and
S₀. Rule 5 selects the R₀ arm. Entering along arm B exchanges the first two
ligands. The result is lowercase and is invariant on reflection. -/
def SideRing.entrySense? (s : SideRing) (g : Geometry) (fork : Nat) : Option RS := do
  let near ← s.nearHand? g fork
  let far ← s.farHand? g
  return if far == .R then near else near.swap

theorem entrySense_mirror (s : SideRing) (g : Geometry) (fork : Nat) :
    s.entrySense? (mirror g) fork = s.entrySense? g fork := by
  simp only [SideRing.entrySense?,SideRing.nearHand?,SideRing.farHand?,
    LocalizedGenericMarkedRecalculation.readback_mirror]
  cases readback? g [s.nearA,s.nearB,fork,s.entryH] with
  | none => rfl
  | some a =>
    cases readback? g [s.farA,s.farB,s.methyl,s.distalH] with
    | none => cases a <;> rfl
    | some b => cases a <;> cases b <;> rfl

/-- Geometric meaning of the Rule 5 decision, including missing and flat
readings. Selecting the other retained arm physically swaps the first two
ligands in the coordinate readback. -/
theorem entrySense_rule5 (s : SideRing) (g : Geometry) (fork : Nat) :
    s.entrySense? g fork = (s.farHand? g).bind fun d =>
      if d == .R then s.nearHand? g fork
      else readback? g [s.nearB,s.nearA,fork,s.entryH] := by
  rw [LocalizedMarkedTerminalGaugeSwap.readback_swap12 g s.nearA s.nearB fork s.entryH]
  unfold SideRing.entrySense? SideRing.nearHand?
  cases s.farHand? g with
  | none => cases readback? g [s.nearA,s.nearB,fork,s.entryH] <;> rfl
  | some d => cases d <;> cases readback? g [s.nearA,s.nearB,fork,s.entryH] <;> rfl

private def symbol : RS → BlueBookP92.Rule4cSymbol
  | .R => .r
  | .S => .s

/-- Outer failure means a required geometry or comparison is unavailable.
An inner absence records a completed tie between the two ligands. -/
def Fork.ranking? (f : Fork) (g : Geometry) : Option (Option (Nat × Nat)) := do
  let l ← f.left.entrySense? g f.center
  let r ← f.right.entrySense? g f.center
  match ← BlueBookP92.rule4cDecision? (symbol l) (symbol r) with
  | .gt => return some (f.left.entry,f.right.entry)
  | .lt => return some (f.right.entry,f.left.entry)
  | .eq => return none

def Fork.order? (f : Fork) (g : Geometry) := (f.ranking? g).join

def Fork.physicalHand? (f : Fork) (g : Geometry) : Option (Option RS) := do
  let some (a,b) ← f.ranking? g | return none
  return some (← readback? g [a,b,f.main,f.hydrogen])

theorem ranking_mirror (f : Fork) (g : Geometry) : f.ranking? (mirror g) = f.ranking? g := by
  simp only [Fork.ranking?,entrySense_mirror]

theorem order_mirror (f : Fork) (g : Geometry) : f.order? (mirror g) = f.order? g := by
  simp only [Fork.order?,ranking_mirror]

theorem ranking_tied_iff (f : Fork) (g : Geometry) :
    f.ranking? g = some none ↔ ∃ h, f.left.entrySense? g f.center = some h ∧
      f.right.entrySense? g f.center = some h := by
  unfold Fork.ranking?
  cases f.left.entrySense? g f.center with
  | none => simp
  | some l => cases f.right.entrySense? g f.center with
    | none => simp
    | some r => cases l <;> cases r <;> simp [symbol,BlueBookP92.rule4cDecision?,
        BlueBookP92.rule4cFamily,BlueBookP92.rule4cPriority,BlueBookP92.higherNatDecision]

/-- The two possible correspondences of the equal-length paths either
preserve both local frames or reverse both. These are all the marked CH
frames in an antipodally methylated side ring. -/
def SideRing.aligns (s t : SideRing) (g : Geometry) (fork : Nat) : Prop :=
  ∃ n d, s.nearHand? g fork = some n ∧ s.farHand? g = some d ∧
    ((t.nearHand? g fork = some n ∧ t.farHand? g = some d) ∨
     (t.nearHand? g fork = some n.swap ∧ t.farHand? g = some d.swap))

/-- A completed tie is exactly the existence of a path correspondence
preserving both tetrahedral configurations. Exchanging the two entire
rings transposes the first two ligands at the fork. -/
theorem exchange_iff_tied (f : Fork) (g : Geometry) :
    f.left.aligns f.right g f.center ↔ f.ranking? g = some none := by
  rw [ranking_tied_iff]
  simp only [SideRing.aligns,SideRing.entrySense?]
  cases f.left.nearHand? g f.center <;> cases f.left.farHand? g <;>
    cases f.right.nearHand? g f.center <;> cases f.right.farHand? g <;>
    simp_all
  rename_i a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- At either ring's distal sphere, exactly one of its two opposite
upper-case auxiliaries matches each possible Rule 4b reference. Choosing
either starting arm gives the same ranked like/unlike list on both rings. -/
theorem distal_pairs_tie (refL refR l r : RS) :
    ([l,l.swap].map (fun h => BlueBookP92.rule4bPairPriority (if h == refL then .like else .unlike))).insertionSort (· ≥ ·) =
    ([r,r.swap].map (fun h => BlueBookP92.rule4bPairPriority (if h == refR then .like else .unlike))).insertionSort (· ≥ ·) := by
  cases refL <;> cases refR <;> cases l <;> cases r <;> decide

/-- At the distal CH the two paths carry opposite entry auxiliaries and
a common fork auxiliary. Rule 4b selects the like pair. -/
def distalReading (near far fork : RS) : RS :=
  if near == fork then far else far.swap

theorem distal_like_pair (near far fork : RS) :
    BlueBookP92.rule4bPairDecision (if near == fork then .like else .unlike)
      (if near.swap == fork then .like else .unlike) = (if near == fork then .gt else .lt) ∧
    distalReading near far fork = (if (if far == .R then near else near.swap) == .R
      then fork else fork.swap) := by
  cases near <;> cases far <;> cases fork <;> decide

def Fork.distalHand? (f : Fork) (g : Geometry) (s other : SideRing) : Option RS := do
  let near ← s.nearHand? g f.center
  let far ← s.farHand? g
  let aux ← readback? g [f.main,other.entry,s.entry,f.hydrogen]
  return distalReading near far aux

/-- Use the actual ranked fork in the distal-rooted digraph when the
three attached rings have independent lengths. -/
def SideRing.distalFrom? (s : SideRing) (g : Geometry) (fork : Nat) (aux : RS) : Option RS := do
  return distalReading (← s.nearHand? g fork) (← s.farHand? g) aux

/-- In the two distal-rooted digraphs the Rule 1a order exchanges the
entered and intact ring at the fork. If the attachment senses agree, this
transposition reverses the distal descriptors for every coordinate table. -/
theorem tied_distal_opposite (f : Fork) (g : Geometry) (tie : f.ranking? g = some none) :
    f.distalHand? g f.right f.left = (f.distalHand? g f.left f.right).map RS.swap := by
  obtain ⟨h,l,r⟩ := (ranking_tied_iff f g).mp tie
  revert l r
  unfold Fork.distalHand? SideRing.entrySense?
  rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23 g f.main f.right.entry f.left.entry f.hydrogen]
  cases f.left.nearHand? g f.center <;> cases f.left.farHand? g <;>
    cases f.right.nearHand? g f.center <;> cases f.right.farHand? g <;> simp
  rename_i a b c d
  cases aux : readback? g [f.main,f.right.entry,f.left.entry,f.hydrogen] with
  | none => simp
  | some v => cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> cases h <;> decide


end TetraStereo.Engine.RingCyclicPendant
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.closure_priority
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.verifiedPath_priority
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.entrySense_mirror
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.distal_like_pair
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.order_mirror
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.entrySense_rule5
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.distal_pairs_tie
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.exchange_iff_tied
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.tied_distal_opposite
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.profile_priority_exact
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.longer_central_priority
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.core_crossing
assert_kernel_only TetraStereo.Engine.RingCyclicPendant.fork_hand_crossing
