import PartnerDepth
import RawRingClosure
import TetraStereo.OneCenter.ExplicitHydrogenMancudeKekulePreservation
import TetraStereo.OneCenter.RawExpandedIntakeConstruction

/-! Topology of the written shared-donor family at every ring size. -/
namespace PartnerRingTopology
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RawRingClosure PartnerDepth.Molecules
open private path twoArms baseAtoms arms first second endAtom carbon from PartnerDepth

def start (n : Nat) (right : Bool) := if right then 5+(n+4) else 5
def arm (n : Nat) (right : Bool) := List.range' (start n right) (n+4)
def molecularGraph (n : Nat) (once high : Bool) := (skeleton n once high).withExplicitHydrogens

private theorem path_chain (m : RawMolecule) (xs : List Nat) (sub : ∀ e ∈ path xs, e ∈ m.bonds) :
    xs.IsChain (Linked m) := by
  induction xs using List.twoStepInduction with
  | nil => exact .nil
  | singleton => exact .singleton _
  | cons_cons a b rest _ ih =>
    apply List.isChain_cons_cons.mpr
    have edges : path (a::b::rest) = ⟨a,b,.single⟩ :: path (b::rest) := rfl
    exact ⟨⟨_,sub _ (by rw [edges]; exact List.mem_cons_self),
      by simp [RawBond.connects]⟩,ih b (fun e he => sub e (by rw [edges]; exact List.mem_cons_of_mem _ he))⟩

private theorem arm_edges (n : Nat) (once high right : Bool) :
    (0 :: arm n right ++ [2]).IsChain (Linked (molecularGraph n once high)) := by
  apply path_chain
  intro e he
  apply (skeleton n once high).withExplicitHydrogens_oldBond_mem
  cases right <;> simp only [arm,start,ite_true,ite_false,Bool.false_eq_true] at he <;>
    simp only [skeleton,List.singleton_append,List.mem_append] <;> tauto

private theorem walk (n : Nat) (once high right : Bool) :
    (0 :: arm n right ++ 2 :: (arm n (!right)).reverse ++ [0]).IsChain (Linked (molecularGraph n once high)) := by
  have back := List.isChain_reverse.mpr ((arm_edges n once high (!right)).imp (fun _ _ h => linked_comm h))
  have tail : (2 :: ((arm n (!right)).reverse ++ [0])).IsChain (Linked (molecularGraph n once high)) := by
    simpa [List.reverse_append,List.append_assoc] using back
  have joined := (List.isChain_cons_split (R := Linked (molecularGraph n once high)) (a := 0) (l₁ := arm n right) (c := 2)
    (l₂ := (arm n (!right)).reverse ++ [0])).mpr ⟨arm_edges n once high right,tail⟩
  simpa only [List.cons_append,List.append_assoc] using joined

private theorem simple (n : Nat) (right : Bool) :
    (0 :: arm n right ++ 2 :: (arm n (!right)).reverse).Nodup := by
  cases right <;> simp [arm,start,List.nodup_append,List.nodup_range'] <;> grind

/-- Visit the donor by the selected arm and stop two atoms short of
closing at the construction root. -/
def middle (n : Nat) (right : Bool) :=
  arm n right ++ 2 :: (List.range' (start n (!right)+2) (n+2)).reverse

private theorem split_arm (n : Nat) (right : Bool) :
    arm n right = start n right :: (start n right+1) :: List.range' (start n right+2) (n+2) := rfl

private theorem route (n : Nat) (right : Bool) :
    middle n right ++ [start n (!right)+1,start n (!right)] =
      arm n right ++ 2 :: (arm n (!right)).reverse := by
  rw [split_arm n (!right)]
  simp [middle,List.append_assoc]

private theorem bound (n : Nat) (once high : Bool) : 0 < (molecularGraph n once high).atomCount := by
  rw [molecularGraph,RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]
  have h : 0 < (skeleton n once high).atomCount := by
    cases once <;> simp [skeleton,atomCount,baseAtoms,arms,first,second]
  omega

/-- On both approaches, in both copy-policy fixtures and for either
halogen placement, the expanded graph reaches the other arm's first carbon
as a real occurrence. Its next edge closes on atom 0 at depth 2n+10;
the duplicate represents the original root at Rule 1b distance zero. -/
theorem whole_ring_return (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    let a := start n (!right)
    let interior := middle n right
    let hist := a :: (a+1) :: interior.reverse ++ [0]
    let last : CanonicalBranchNode := ⟨a,a+1,hist,.realAtom⟩
    let copy : CanonicalBranchNode := ⟨0,a,0 :: hist,.ringDuplicate 0⟩
    RingChemicalPriority.occurrence? m (0 :: arm n right ++ 2 :: (arm n (!right)).reverse) = some last ∧
      copy ∈ m.canonicalChildren last ∧ m.canonicalChildren copy = [] ∧ copy.depth = 2*n+10 := by
  dsimp only
  let a := start n (!right)
  let body := middle n right
  have ring := walk n once high right
  have allEdges : ((0 :: body ++ [a+1,a]) ++ [0]).IsChain (Linked (molecularGraph n once high)) := by
    change ((0 :: (middle n right ++ [start n (!right)+1,start n (!right)])) ++ [0]).IsChain _
    rw [route]
    simpa [List.append_assoc] using ring
  have finalEdges : (0 :: ((body ++ [a+1]) ++ (a :: [0]))).IsChain (Linked (molecularGraph n once high)) := by
    simpa [List.append_assoc] using allEdges
  obtain ⟨out,back⟩ := (List.isChain_cons_split (l₁ := body++[a+1]) (c := a) (l₂ := [0])).mp finalEdges
  have len : body.length+3 = 2*n+10 := by simp [body,middle,arm]; omega
  have itinerary : (0 :: body ++ [a+1,a]) = (0 :: arm n right ++ 2 :: (arm n (!right)).reverse) :=
    congrArg (0 :: ·) (route n right)
  have proof := cycle_return (molecularGraph n once high) 0 body (a+1) a (bound ..)
    (by rw [itinerary]; exact simple ..)
    (by simpa [List.append_assoc] using out) (List.isChain_pair.mp back)
  dsimp only at proof
  rw [len,itinerary] at proof
  exact proof



open private realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut

/-- The two occurrences of the shared donor are real at sphere n+5.
Its outgoing return arm takes another n+5 bonds to reach the root copy. -/
theorem donor_and_return_depth (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    let xs := arm n right
    ∃ d : CanonicalBranchNode, RingChemicalPriority.occurrence? m (0 :: xs ++ [2]) = some d ∧
      d.atom = 2 ∧ d.provenance = .realAtom ∧ d.history = 2 :: xs.reverse ++ [0] ∧
      d.depth = n+5 ∧ 2*n+10 - d.depth = n+5 := by
  dsimp only
  have simpleArm : (0 :: (arm n right ++ [2])).Nodup := by
    cases right <;> simp [arm,start,List.nodup_append,List.nodup_range'] <;> grind
  have run := real_itinerary (molecularGraph n once high) 0 (arm n right ++ [2]) (bound ..)
    simpleArm (arm_edges n once high right)
  refine ⟨_,run,?_⟩
  simp [List.foldl_append,realStep,fold_history,canonicalCenterRoot,CanonicalBranchNode.depth,arm]
  omega

/-- A single-bond segment enters atom lo, traverses 'steps' consecutive
bonds, and may terminate on a shared fork outside the interval. -/
structure Segment where
  entry : Nat
  lo : Nat
  steps : Nat
  cap : Option Nat

private def single (a b : Nat) : RawBond := ⟨a,b,.single⟩

def Segment.bonds (s : Segment) : List RawBond :=
  single s.entry s.lo :: (List.range' s.lo s.steps).map (fun i => single i (i+1)) ++
    s.cap.toList.map (single (s.lo+s.steps))

private theorem piece (p s k : Nat) (cap : Option Nat) :
    path (p :: List.range' s (k+1) ++ cap.toList) = (Segment.mk p s k cap).bonds := by
  induction k generalizing p s with
  | zero => cases cap <;> rfl
  | succ k ih =>
    change single p s :: path (s :: List.range' (s+1) (k+1) ++ cap.toList) = _
    rw [ih]
    simp [Segment.bonds,List.range'_succ,show s+1+k = s+(k+1) by omega]

private theorem open_piece (p s k : Nat) :
    path (p :: List.range' s (k+1)) = (Segment.mk p s k none).bonds := by simpa using piece p s k none

/-- The two ring arms, tether, comparison side chain, then both arms at
each of the two alkene-like forks, in their actual written bond order. -/
def segments (n : Nat) : List Segment :=
  let l := n+4
  let s := 7+4*l
  let u := s+2*n+6
  [⟨0,5,n+3,some 2⟩, ⟨0,5+l,n+3,some 2⟩,
   ⟨2,5+2*l,n+3,some 3⟩, ⟨3,5+3*l,l+1,none⟩,
   ⟨1,s,n+1,none⟩, ⟨1,s+n+2,n+3,none⟩,
   ⟨4,u,n+1,none⟩, ⟨4,u+n+2,n+3,none⟩]

theorem heavy_bonds (n : Nat) (once high : Bool) :
    (skeleton n once high).bonds =
      [⟨0,1,.double⟩,⟨3,4,if once then .single else .double⟩] ++
        (segments n).flatMap Segment.bonds := by
  have capped (p s k t : Nat) : path (p :: (List.range' s (k+1) ++ [t])) =
      (Segment.mk p s k (some t)).bonds := piece p s k (some t)
  simp only [skeleton,twoArms,segments,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.cons_append,List.nil_append,List.append_assoc]
  simp only [open_piece,capped]

/-- All and only the oriented edges in a segment, including both end bonds. -/
theorem in_segment (s : Segment) (a b : Nat) (kind : ParsedBondKind) :
    (⟨a,b,kind⟩ : RawBond) ∈ s.bonds ↔ kind = .single ∧
      ((a = s.entry ∧ b = s.lo) ∨ (s.lo ≤ a ∧ a < s.lo+s.steps ∧ b = a+1) ∨
        (a = s.lo+s.steps ∧ s.cap = some b)) := by
  cases s with
  | mk entry lo steps cap =>
    cases cap <;> simp [Segment.bonds,single,List.mem_range'_1] <;> grind

def joined (m : RawMolecule) (a b : Nat) (kind : ParsedBondKind) : Prop :=
  (⟨a,b,kind⟩ : RawBond) ∈ m.bonds ∨ (⟨b,a,kind⟩ : RawBond) ∈ m.bonds

/-- Exact heavy neighbours of the five distinguished atoms. The tuple
lists the target ends, shared donor, comparison fork and its partner. -/
theorem fork_inventory (n : Nat) (once high : Bool) (b : Nat) (k : ParsedBondKind) :
    let m := skeleton n once high
    let l := n+4
    let s := 7+4*l
    let u := s+2*n+6
    let central := if once then ParsedBondKind.single else .double
    (joined m 0 b k ↔ (b=1 ∧ k=.double) ∨ ((b=5 ∨ b=5+l) ∧ k=.single)) ∧
    (joined m 1 b k ↔ (b=0 ∧ k=.double) ∨ ((b=s ∨ b=s+n+2) ∧ k=.single)) ∧
    (joined m 2 b k ↔ (b=4+l ∨ b=4+2*l ∨ b=5+2*l) ∧ k=.single) ∧
    (joined m 3 b k ↔ (b=4 ∧ k=central) ∨ ((b=4+3*l ∨ b=5+3*l) ∧ k=.single)) ∧
    (joined m 4 b k ↔ (b=3 ∧ k=central) ∨ ((b=u ∨ b=u+n+2) ∧ k=.single)) := by
  dsimp only
  simp only [joined,heavy_bonds,segments,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.flatMap_cons,List.flatMap_nil,in_segment,RawBond.mk.injEq,Option.some.injEq,
    reduceCtorEq,false_and,and_false,or_false,false_or,true_and,and_true]
  split_ands <;> constructor <;> intro h <;> grind (splits := 40)


private theorem old_step (m : RawMolecule) (state : HydrogenExpansionState) (idx : Nat) (e : RawBond)
    (old : e.target < state.1.length) :
    e ∈ (withExplicitHydrogensStep m state idx).2.1 ↔ e ∈ state.2.1 := by
  simp only [withExplicitHydrogensStep]
  split
  · rfl
  · change e ∈ spliceHydrogenBondsWithPredecessor _ _ _ _ ↔ _
    rw [(spliceHydrogenBondsWithPredecessor_perm ..).mem_iff,List.mem_append]
    constructor
    · rintro (h|h)
      · exact h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
        dsimp only at old
        omega
    · exact Or.inl

private theorem old_fold (m : RawMolecule) (xs : List Nat) (state : HydrogenExpansionState) (e : RawBond)
    (old : e.target < state.1.length) :
    e ∈ (xs.foldl (withExplicitHydrogensStep m) state).2.1 ↔ e ∈ state.2.1 := by
  induction xs generalizing state with
  | nil => rfl
  | cons i xs ih =>
    have bound : e.target < (withExplicitHydrogensStep m state i).1.length := by
      simp only [withExplicitHydrogensStep]
      split <;> simp_all
      omega
    rw [List.foldl_cons,ih _ bound,old_step _ _ _ _ old]

/-- Hydrogen expansion can reorder written bonds. Every original target
index has exactly the same bond membership, including orientation and kind. -/
theorem expanded_old_edge (m : RawMolecule) (e : RawBond) (old : e.target < m.atomCount) :
    e ∈ m.withExplicitHydrogens.bonds ↔ e ∈ m.bonds := by
  rw [withExplicitHydrogens_bonds_eq_fold]
  apply old_fold
  simpa [initialHydrogenExpansionState,atomCount] using old

theorem expanded_heavy_joined (m : RawMolecule) (a b : Nat) (k : ParsedBondKind)
    (ha : a < m.atomCount) (hb : b < m.atomCount) :
    joined m.withExplicitHydrogens a b k ↔ joined m a b k := by
  unfold joined
  rw [expanded_old_edge _ _ hb,expanded_old_edge _ _ ha]



private theorem expanded_block (m : RawMolecule) (pre block rest : List AtomSpec)
    (written : m.atoms = pre ++ block ++ rest) :
    (List.range' pre.length block.length).map m.withExplicitHydrogens.atomZAt =
      block.map (fun a => a.element.atomicNumber) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have inside : i < block.length := by simpa using hj
    have look : m.atomAt? (pre.length+i) = some block[i] := by
      simp only [atomAt?,listGet?_eq_getElem?,written,List.append_assoc]
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
    have newLook := m.withExplicitHydrogens_atomAt?_of_lt _ _ look
    simp [atomZAt,newLook,materializedAtomSpec]

/-- Atomic numbers in physical order along the carbon and ether arms. -/
def labels (n x y : Nat) :=
  List.replicate (n+1) 6 ++ x :: 8 :: (List.replicate (n+2) 6 ++ [y])

/-- In the hydrogen-expanded molecule the full raw carbon and ether blocks
at the two forks have these labels for every n. Their endpoints can be
arbitrarily far from the alkene. -/
theorem arm_elements (n : Nat) (once high : Bool) :
    let s := 7+4*(n+4)
    let u := s+2*n+6
    let z := (molecularGraph n once high).atomZAt
    (List.range' s (2*n+6)).map z = labels n (if high then 35 else 9) (if high then 9 else 35) ∧
    (List.range' u (2*n+6)).map z = labels n 17 17 := by
  let base := baseAtoms n once
  let swappedArm := arms n (endAtom high) (endAtom (!high))
  let fixed := arms n (AtomSpec.aliphatic .Cl) (AtomSpec.aliphatic .Cl)
  have baseLen : base.length = 7+4*(n+4) := by cases once <;> simp [base,baseAtoms]
  have armLen (x y) : (arms n x y).length = 2*n+6 := by simp [arms,first,second]; omega
  have varLen : swappedArm.length = 2*n+6 := armLen ..
  have fixLen : fixed.length = 2*n+6 := armLen ..
  have left := expanded_block (skeleton n once high) base swappedArm fixed rfl
  have right := expanded_block (skeleton n once high) (base++swappedArm) fixed [] (by simp [skeleton,base,swappedArm,fixed])
  rw [baseLen,varLen] at left
  rw [List.length_append,baseLen,varLen,fixLen] at right
  have shift : 7+4*(n+4)+(2*n+6) = 7+4*(n+4)+2*n+6 := by omega
  rw [shift] at right
  dsimp only
  unfold molecularGraph
  constructor
  · rw [left]
    cases high <;> simp [swappedArm,arms,endAtom,first,second,carbon,labels,AtomSpec.aliphatic,Element.atomicNumber]
  · rw [right]
    simp [fixed,arms,first,second,carbon,labels,AtomSpec.aliphatic,Element.atomicNumber]


/-- The bond count includes one record per written bond, irrespective of
its multiplicity. Both scaffolds have the same numbers of atoms and bonds. -/
theorem heavy_counts (n : Nat) (once high : Bool) :
    (skeleton n once high).atomCount = 8*n+35 ∧ (skeleton n once high).bonds.length = 8*n+35 := by
  constructor
  · cases once <;> simp [skeleton,atomCount,baseAtoms,arms,first,second] <;> omega
  · rw [heavy_bonds]
    simp [segments,Segment.bonds]
    omega

abbrev Reach (m : RawMolecule) := Relation.ReflTransGen (Linked m) 0

private theorem reaches_segment {n once high} (s : Segment) (member : s ∈ segments n)
    (entered : Reach (skeleton n once high) s.entry) :
    (∀ i ≤ s.steps, Reach (skeleton n once high) (s.lo+i)) ∧
      ∀ c, s.cap = some c → Reach (skeleton n once high) c := by
  have edge (a b) (h : (⟨a,b,.single⟩ : RawBond) ∈ s.bonds) :
      Linked (skeleton n once high) a b := by
    refine ⟨⟨a,b,.single⟩,?_,by simp [RawBond.connects]⟩
    rw [heavy_bonds]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,member,h⟩)
  have run (i : Nat) (bound : i ≤ s.steps) : Reach (skeleton n once high) (s.lo+i) := by
    induction i with
    | zero => exact entered.tail (edge _ _ ((in_segment ..).mpr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩))
    | succ i ih =>
      exact (ih (by omega)).tail (edge _ _ ((in_segment ..).mpr
        ⟨rfl,Or.inr (Or.inl ⟨by omega,by omega,rfl⟩)⟩))
  exact ⟨run,fun c hc => (run s.steps (by omega)).tail (edge _ _ ((in_segment ..).mpr
    ⟨rfl,Or.inr (Or.inr ⟨rfl,hc⟩)⟩))⟩

/-- Every heavy atom in the actual generator is connected to the root.
Together with the exact bond count this gives one independent cycle. -/
theorem heavy_connected (n : Nat) (once high : Bool) (v : Nat)
    (inside : v < (skeleton n once high).atomCount) : Reach (skeleton n once high) v := by
  let m := skeleton n once high
  let l := n+4
  have r0 : Reach m 0 := .refl
  have r1 : Reach m 1 := r0.tail ⟨⟨0,1,.double⟩,by simp [m,skeleton],rfl⟩
  have r2 := (reaches_segment (n := n) ⟨0,5,n+3,some 2⟩ (by simp [segments]) r0).2 2 rfl
  have r3 := (reaches_segment (n := n) ⟨2,5+2*l,n+3,some 3⟩ (by simp [segments,l]) r2).2 3 rfl
  have r4 : Reach m 4 := r3.tail ⟨⟨3,4,if once then .single else .double⟩,by simp [skeleton],rfl⟩
  have forks (w : Nat) (small : w < 5) : Reach m w := by
    interval_cases w <;> assumption
  by_cases small : v < 5
  · exact forks v small
  · rw [(heavy_counts n once high).1] at inside
    have cover : ∃ s ∈ segments n, s.lo ≤ v ∧ v ≤ s.lo+s.steps := by
      simp [segments]
      omega
    obtain ⟨s,member,lo,hi⟩ := cover
    have entry : s.entry < 5 := by
      simp [segments] at member
      rcases member with h|h|h|h|h|h|h|h <;> subst s <;> norm_num
    have got := (reaches_segment s member (forks _ entry)).1 (v-s.lo) (by omega)
    simpa [Nat.add_sub_of_le lo] using got

open RingAlkeneAuxiliary
open private comparisonRoot? children source from TetraStereo.Engine.RingAlkeneAuxiliary

private def childAt (t : CanonicalSourceTree) (a : Nat) : Option CanonicalSourceTree := do
  let [child] := (children t).filter (fun x => (source x).atom == a && !(source x).forcedLeaf) | none
  return child

/-- Replay the complete physical ring itinerary in each projected reference
tree. Check every history, including the first outward carbon at the donor. -/
private def inspect (n : Nat) (right : Bool) (t : CanonicalSourceTree) : Bool := Id.run do
  let r := arm n right
  let other := arm n (!right)
  let mut here := t
  let mut visited := [0]
  let itinerary : List Nat := r ++ [2] ++ other.reverse
  for id in itinerary do
    let some next := childAt here id | return false
    let expected : CanonicalBranchNode := ⟨id,(source here).atom,id::visited,.realAtom⟩
    if source next != expected then return false
    here := next
    visited := id::visited
  let hits := (children here).filter fun x => (source x).atom == 0
  let [copy] := hits | return false
  let expected : CanonicalBranchNode := ⟨0,start n (!right),0 :: visited,.ringDuplicate 0⟩
  return source copy == expected && (children copy).isEmpty && (source copy).depth == 2*n+10

def replay : IO Unit := do
  for n in [0,1,2,3,5,8] do
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing authoritative source tree")
        let edge := RingCoreCopies.joins [(0,1)]
        for counted in [false,true] do
          let t := RingCoreCopies.project edge (fun a b => counted && edge a b) root
          for right in [false,true] do
            unless inspect n right t do throw (IO.userError s!"failed itinerary {n} {once} {high} {counted} {right}")
    IO.println s!"ring atoms {2*n+10}, donor to closure {n+5}, root to closure {2*n+10}; 16 physical itineraries"

end PartnerRingTopology
assert_kernel_only PartnerRingTopology.donor_and_return_depth
assert_kernel_only PartnerRingTopology.whole_ring_return
assert_kernel_only PartnerRingTopology.heavy_bonds
assert_kernel_only PartnerRingTopology.fork_inventory
assert_kernel_only PartnerRingTopology.expanded_heavy_joined

assert_kernel_only PartnerRingTopology.arm_elements

assert_kernel_only PartnerRingTopology.heavy_counts
assert_kernel_only PartnerRingTopology.heavy_connected

#eval PartnerRingTopology.replay
