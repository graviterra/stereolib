import CoreCopyControl

/-! Transfer a first unequal atom through fixed ranked sibling slots, keeping
the production positional addresses and allowing arbitrary later spheres. -/
namespace PartnerDepth
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule

abbrev Layer := List CanonicalAtomicEntry
abbrev Spheres := Nat → Layer

/-- A pair of equal-address occurrences first distinguished at zero-based depth d. -/
structure Difference (a b : Spheres) (d : Nat) (address : List Nat) (x y : CIPAtomicLabel) : Prop where
  earlier : ∀ j < d, a j = b j
  site : ∃ (before afterA afterB : Layer),
    a d = before ++ (address,x)::afterA ∧ b d = before ++ (address,y)::afterB

/-- The sibling rows on either side of a selected child are already in ranked,
parent-addressed order. Both can contain any number of branches. -/
structure Frame where
  root : CIPAtomicLabel
  slot : Nat
  earlier : Spheres
  later : Spheres

def Frame.wrap (f : Frame) (a : Spheres) : Spheres
  | 0 => [([],f.root)]
  | k+1 => f.earlier k ++ prefixCanonicalAtomicLayer f.slot (a k) ++ f.later k

theorem Difference.wrap {a b d path x y} (h : Difference a b d path x y) (f : Frame) :
    Difference (f.wrap a) (f.wrap b) (d+1) (f.slot::path) x y := by
  constructor
  · intro j hj
    cases j with
    | zero => rfl
    | succ j => simp only [Frame.wrap,h.earlier j (by omega)]
  · obtain ⟨p,s,t,ha,hb⟩ := h.site
    refine ⟨f.earlier d ++ prefixCanonicalAtomicLayer f.slot p,
      prefixCanonicalAtomicLayer f.slot s ++ f.later d,
      prefixCanonicalAtomicLayer f.slot t ++ f.later d,?_,?_⟩ <;>
      simp_all [Frame.wrap,prefixCanonicalAtomicLayer,List.append_assoc]

def wrapAll (fs : List Frame) (a : Spheres) := fs.foldr Frame.wrap a

theorem Difference.through {a b d path x y} (h : Difference a b d path x y) (fs : List Frame) :
    Difference (wrapAll fs a) (wrapAll fs b) (d+fs.length) (fs.map Frame.slot ++ path) x y := by
  induction fs with
  | nil => exact h
  | cons f fs ih => simpa [wrapAll,Nat.add_assoc] using ih.wrap f

private theorem skip {α : Type} (cmp : α → α → Ordering) (self : ∀ x, cmp x x = .eq)
    (p a b : List α) : List.compareLex cmp (p++a) (p++b) = List.compareLex cmp a b := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,List.compareLex_cons_cons,self,ih,Ordering.then]

private theorem selfList {α : Type} (cmp : α → α → Ordering) (self : ∀ x, cmp x x = .eq)
    (p : List α) : List.compareLex cmp p p = .eq := by
  simpa using skip cmp self p [] []

private theorem sameAddress (p : List Nat) (x y : CIPAtomicLabel) :
    compareSparseCanonicalEntry compareCIPAtomicLabel (p,x) (p,y) = compareCIPAtomicLabel x y := by
  have eqn : compareCanonicalPath p p = .eq := selfList compare (fun _ => by simp) p
  simp [compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,eqn]

private theorem entrySelf (e : CanonicalAtomicEntry) :
    compareSparseCanonicalEntry compareCIPAtomicLabel e e = .eq :=
  (sameAddress e.1 e.2 e.2).trans (compareCIPAtomicLabel_self _)

def observed (a : Spheres) (k : Nat) : List Layer := (List.range k).map a

/-- The decisive sphere suffices for the production Rule 1a comparator for
every possible continuation. All shorter observations coincide. -/
theorem Difference.compare {a b d path x y} (h : Difference a b d path x y)
    (strict : compareCIPAtomicLabel x y ≠ .eq) (tailA tailB : List Layer) :
    (∀ k ≤ d, observed a k = observed b k) ∧
    compareSparseCanonicalLayers compareCIPAtomicLabel
      (observed a (d+1) ++ tailA) (observed b (d+1) ++ tailB) = compareCIPAtomicLabel x y := by
  have eqn (k) (hk : k ≤ d) : observed a k = observed b k := by
    apply List.map_congr_left
    intro j hj
    exact h.earlier j (by have := List.mem_range.mp hj; omega)
  refine ⟨eqn,?_⟩
  obtain ⟨p,s,t,ha,hb⟩ := h.site
  have row : compareSparseCanonicalLayer compareCIPAtomicLabel (a d) (b d) = compareCIPAtomicLabel x y := by
    rw [ha,hb,compareSparseCanonicalLayer,skip _ entrySelf,List.compareLex_cons_cons,sameAddress]
    cases v : compareCIPAtomicLabel x y <;> simp_all
  have extend (z : Spheres) : observed z (d+1) = observed z d ++ [z d] := by simp [observed,List.range_succ]
  rw [extend,extend,eqn d (by omega)]
  simp only [List.append_assoc,List.singleton_append,compareSparseCanonicalLayers]
  have sameLayer (z : Layer) : compareSparseCanonicalLayer compareCIPAtomicLabel z z = .eq :=
    selfList _ entrySelf z
  rw [skip _ sameLayer,List.compareLex_cons_cons,row]
  cases v : compareCIPAtomicLabel x y <;> simp_all

/-- A saturated methylene contributes one continuing carbon/halogen ray
and two terminal protium occurrences. Number the senior continuing ray zero. -/
def methylene : Frame := ⟨⟨6,1⟩,0,fun _ => [],fun
  | 0 => [([1],⟨1,1⟩),([2],⟨1,1⟩)]
  | _+1 => []⟩

def tip (z : Nat) : Spheres
  | 0 => [([],⟨z,1⟩)]
  | _+1 => []

def haloalkyl (n z : Nat) := wrapAll (List.replicate n methylene) (tip z)

theorem halo_difference (n x y : Nat) :
    Difference (haloalkyl n x) (haloalkyl n y) n (List.replicate n 0) ⟨x,1⟩ ⟨y,1⟩ := by
  have h : Difference (tip x) (tip y) 0 [] ⟨x,1⟩ ⟨y,1⟩ :=
    ⟨by omega,⟨[],[],[],rfl,rfl⟩⟩
  simpa [haloalkyl,methylene] using h.through (List.replicate n methylene)

/-- In any common ranked environment the fluorinated and brominated chains
have identical observations through the final methylene, with opposite
complete Rule 1a priorities against a chlorinated chain. -/
theorem halo_threshold (n : Nat) (outer : List Frame) :
    let d := n + outer.length
    let arm := fun z => wrapAll outer (haloalkyl n z)
    (∀ k ≤ d, observed (arm 9) k = observed (arm 35) k) ∧
      ∀ a b : List Layer,
        compareSparseCanonicalLayers compareCIPAtomicLabel
          (observed (arm 9) (d+1) ++ a) (observed (arm 17) (d+1) ++ b) = .lt ∧
        compareSparseCanonicalLayers compareCIPAtomicLabel
          (observed (arm 35) (d+1) ++ a) (observed (arm 17) (d+1) ++ b) = .gt := by
  exact ⟨(((halo_difference n 9 35).through outer).compare (by decide) [] []).1,fun a b =>
    ⟨(((halo_difference n 9 17).through outer).compare (by decide) a b).2,
     (((halo_difference n 35 17).through outer).compare (by decide) a b).2⟩⟩

/-- The returning comparison enters the alkene partner in slot zero and
leaves it along its second-ranked (carbon) ligand. All other ranked branches
may be arbitrary. Both the deciding sphere and the full slot address follow. -/
theorem ringSpine (n : Nat) (near far : Frame) (hn : near.slot = 0) (hf : far.slot = 1)
    (x y : Nat) :
    let outer := List.replicate (n+4) methylene ++ [near,far]
    let arm := fun z => wrapAll outer (haloalkyl (n+1) z)
    Difference (arm x) (arm y) (2*n+7)
      (List.replicate (n+5) 0 ++ [1] ++ List.replicate (n+1) 0) ⟨x,1⟩ ⟨y,1⟩ := by
  dsimp only
  have h := (halo_difference (n+1) x y).through (List.replicate (n+4) methylene ++ [near,far])
  have eqn : n + 1 + (n + 4 + 2) = 2*n+7 := by omega
  simpa [List.replicate_succ',methylene,hn,hf,List.append_assoc,eqn] using h

namespace Molecules
open RingAlkeneAuxiliary
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private CoreCopyControl.block from CoreCopyControl

private def carbon := AtomSpec.aliphatic .C
private def endAtom (high : Bool) := AtomSpec.aliphatic (if high then .Br else .F)
private def first (n : Nat) := List.replicate (n+1) carbon
private def second (n : Nat) := AtomSpec.aliphatic .O :: List.replicate (n+2) carbon

/-- Both paths leave the partner directly. The balancing ether arm terminates
two bonds farther from it than the haloalkyl arm. -/
private def arms (n : Nat) (x y : AtomSpec) :=
  first n ++ x :: (second n ++ [y])

private def cutoff (n k : Nat) (high : Bool) :=
  ((first n ++ [endAtom high]).take k, (second n ++ [endAtom (!high)]).take k)

theorem hidden_before_marker (n k : Nat) (hk : k ≤ n+1) :
    cutoff n k false = cutoff n k true := by
  have a : k ≤ (first n).length := by simpa [first] using hk
  have b : k ≤ (second n).length := by simp [second]; omega
  simp [cutoff,List.take_append_of_le_length a,List.take_append_of_le_length b]

private theorem exchange (p : List AtomSpec) (x y : AtomSpec) :
    (x :: (p ++ [y])).Perm (y :: (p ++ [x])) :=
  ((List.perm_middle (a := y) (l₁ := p) (l₂ := [])).cons x).trans
    ((List.Perm.swap y x (p++[])).trans
      ((List.perm_middle (a := x) (l₁ := p) (l₂ := [])).symm.cons y))

private def path (xs : List Nat) : List RawBond :=
  (xs.zip xs.tail).map fun (a,b) => ⟨a,b,.single⟩

private def twoArms (n q start : Nat) : List RawBond :=
  path (q :: List.range' start (n+2)) ++ path (q :: List.range' (start+n+2) (n+4))

private def baseAtoms (n : Nat) (once : Bool) :=
  let atoms := List.replicate (7+4*(n+4)) carbon
  let carbocation := {carbon with charge := 1, explicitHydrogens? := some 0}
  if once then (atoms.set 3 carbocation).set 4 carbocation else atoms

/-- Atoms 0 and 1 are the target. Donor 2 bears hydrogen and a tether to
the comparison fork 3. Bond 3–4 is a neutral double bond for retention or a
single bond between explicit trivalent carbon cations for counting once. -/
def skeleton (n : Nat) (once high : Bool) : RawMolecule :=
  let l := n+4
  let s := 7+4*l
  let a := List.range' 5 l
  let b := List.range' (5+l) l
  let tether := List.range' (5+2*l) l
  let side := List.range' (5+3*l) (l+2)
  let chloro := AtomSpec.aliphatic .Cl
  {atoms := baseAtoms n once ++ arms n (endAtom high) (endAtom (!high)) ++ arms n chloro chloro
   bonds := [⟨0,1,.double⟩,⟨3,4,if once then .single else .double⟩] ++
     path ([0]++a++[2]) ++ path ([0]++b++[2]) ++ path ([2]++tether++[3]) ++ path (3::side) ++
     twoArms n 1 s ++ twoArms n 4 (s+2*n+6)}

theorem inventory_and_bonds (n : Nat) (once : Bool) :
    (skeleton n once false).atoms.Perm (skeleton n once true).atoms ∧
      (skeleton n once false).bonds = (skeleton n once true).bonds :=
  ⟨(((exchange (second n) (endAtom false) (endAtom true)).append_left (first n)).append_left
    (baseAtoms n once)).append_right _,rfl⟩

private def geom (m : RawMolecule) (n : Nat) : SpatialConfiguration :=
  let l := n+4
  let s := 7+4*l
  let o := s+n+2
  let h := ((m.writtenNeighbors 2).find? fun i => m.atomZAt i == 1).get!
  ⟨(List.range m.atomCount).map fun i =>
    if i == 0 then ⟨0,0,0⟩ else if i == 1 then ⟨3,0,0⟩ else
    if i == 5 then ⟨-1,1,0⟩ else if i == 5+l then ⟨-1,-1,0⟩ else
    if i == o then ⟨4,1,0⟩ else if i == s then ⟨4,-1,0⟩ else
    if i == 2 then ⟨-5,0,0⟩ else if i == 4+l then ⟨-4,1,0⟩ else if i == 4+2*l then ⟨-4,-1,0⟩ else
    if i == 5+2*l then ⟨-6,0,1⟩ else if i == h then ⟨-6,0,-1⟩ else if i == 3 || i == 4 then ⟨-8,0,0⟩ else
    let t : ℚ := i+5
    ⟨t,t*t,t*t*t⟩⟩


private def atAddress (key : CanonicalBranchKey) (depth : Nat) (address : List Nat) :=
  ((key.sourceNodes.getD depth []).find? fun e => e.1 == address).map fun e => e.2.atom

/-- Locate the first changed slot in the paired *complete* incoming and
tether keys, then recover the two source atoms at that slot. -/
private def checkOccurrence (n : Nat) (high right : Bool) (m : RawMolecule)
    (view : CanonicalSourceTree) : IO Unit := do
  let l := n+4
  let start := if right then 5+l else 5
  let path := List.range' start l ++ [2]
  let some rays := donorRays? m 0 path view | throw (IO.userError "missing donor rays")
  let some a := rays.find? (fun r => r.atom == start+l-1) | throw (IO.userError "missing incoming ray")
  let some b := rays.find? (fun r => r.atom == 5+2*l) | throw (IO.userError "missing tether ray")
  let depth := 2*n+7
  let address := List.replicate (n+5) 0 ++ [1] ++ List.replicate (n+1) 0
  let left := a.key.rule1a
  let ref := b.key.rule1a
  let some (x,y) := ((left.getD depth []).zip (ref.getD depth [])).find? (fun (x,y) => x != y)
    | throw (IO.userError "missing unequal entry")
  let s := 7+4*l
  unless a.key.complete && b.key.complete && left.take depth == ref.take depth &&
      x == (address,⟨if high then 35 else 9,1⟩) && y == (address,⟨17,1⟩) &&
      atAddress a.key depth address == some (s+n+1) &&
      atAddress b.key depth address == some (s+3*n+7) &&
      compareSparseCanonicalLayers compareCIPAtomicLabel left ref == (if high then .gt else .lt) do
    throw (IO.userError s!"unexpected comparison for n={n}, right={right}, address={x.1}")

private def checkGraph (n : Nat) (once high : Bool) : IO Unit := do
  let m := (skeleton n once high).withExplicitHydrogens
  let l := n+4
  let oxygen := 7+4*l+n+2
  let g := geom m n
  let some root := comparisonRoot? m 0 | throw (IO.userError "missing complete tree")
  let edge := RingCoreCopies.joins [(0,1)]
  let view := RingCoreCopies.project edge (fun a b => once && edge a b) root
  for right in [false,true] do checkOccurrence n high right m view
  unless RingMonoalkeneReport.Exocyclic.strictReferences? m 1 0 == some (oxygen,7+4*l) do
    throw (IO.userError "changed geometric reference")
  for policy in [false,true] do
    let some plan := compile? m 0 1 policy | throw (IO.userError "missing alkene plan")
    let trans := if once then (!policy || high) else (!policy && high)
    let expected := StereoOutcome.enantiomorphicDoubleBond (if trans then .seqTrans else .seqCis)
    let flipped := RingMonoalkeneReport.Exocyclic.reflectBondOutcome expected
    unless plan.outcome? (fun i => g.positions[i]?) == some expected &&
        plan.outcome? (fun i => g.positions[i]?.map CartesianPoint3.reflectX) == some flipped do
      throw (IO.userError "unexpected plan readback")
  let publicResult : Option StereoOutcome := if once && high then some (.enantiomorphicDoubleBond .seqTrans) else none
  let mirror := ⟨g.positions.map CartesianPoint3.reflectX⟩
  unless ringAlkeneStereoFromRaw? m g 0 1 == publicResult &&
      ringAlkeneStereoFromRaw? m mirror 1 0 == publicResult.map RingMonoalkeneReport.Exocyclic.reflectBondOutcome do
    throw (IO.userError "unexpected public result")
  let kind := if once then "dication" else "diene"
  let marker := if high then "Br" else "F"
  CoreCopyControl.block s!"{kind}-{n}-{marker}" m g [2] 5 oxygen

def replay : IO Unit := do
  for n in [0,1,2,3,5,8] do
    for once in [false,true] do
      let a := (skeleton n once false).withExplicitHydrogens
      let b := (skeleton n once true).withExplicitHydrogens
      unless a.bonds == b.bonds && decide (a.atoms.Perm b.atoms) &&
          (geom a n).positions == (geom b n).positions do throw (IO.userError "isomer inputs differ")
      for high in [false,true] do checkGraph n once high

end Molecules
end PartnerDepth
assert_kernel_only PartnerDepth.Difference.through
assert_kernel_only PartnerDepth.Difference.compare
assert_kernel_only PartnerDepth.halo_threshold
assert_kernel_only PartnerDepth.Molecules.hidden_before_marker
assert_kernel_only PartnerDepth.Molecules.inventory_and_bonds
assert_kernel_only PartnerDepth.ringSpine

#eval PartnerDepth.Molecules.replay
