import TetraStereo.Examples.CumuleneRingSortedTrees

/-! Exchange the two ring arms on the complete raw molecular graph, including
the separately numbered explicit hydrogen atoms on each methylene. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private swapArm start r carbonCount carbonBonds carbonSpec hydrogenParents fork
  TetraStereo.Examples.CumuleneRingFamily.donor relabelBond from TetraStereo.Examples.CumuleneRingFamily
open private carbon_blocks blocks straight fromVertex between edge writtenH hydrogen_blocks
  hydrogenBondsAt headH tailH hPairs row full_row incident successors seeds from TetraStereo.Examples.CumuleneRingRawTrees
set_option autoImplicit false

private def shift (a n v : Nat) :=
  if a ≤ v ∧ v < a+n then v+n else if a+n ≤ v ∧ v < a+2*n then v-n else v

private theorem twice (a n v : Nat) : shift a n (shift a n v) = v := by
  unfold shift
  split <;> (repeat' split) <;> omega

private abbrev hstart (k : Nat) := carbonCount k+5

def exchange (k v : Nat) :=
  if v < carbonCount k then swapArm k v else shift (hstart k) (2*r k) v

private theorem swap_small (k v : Nat) (hv : v < carbonCount k) : swapArm k v < carbonCount k := by
  unfold swapArm
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> (try split) <;> simp [carbonCount,start] at * <;> omega

private theorem shift_large (k v : Nat) (hv : carbonCount k ≤ v) : carbonCount k ≤ shift (hstart k) (2*r k) v := by
  unfold shift hstart
  split <;> (try split) <;> omega

theorem exchange_involutive (k : Nat) : Function.Involutive (exchange k) := by
  intro v
  by_cases hv : v < carbonCount k
  · simp only [exchange,hv,if_true,swap_small k v hv]
    exact ((ring_exchange k).1 v).1
  · have large := shift_large k v (by omega)
    simp [exchange,hv,Nat.not_lt.mpr large,twice]

private theorem bounded_exchange (k v : Nat) : exchange k v < (molecule k).atomCount ↔ v < (molecule k).atomCount := by
  by_cases small : v < carbonCount k
  · have c := swap_small k v small
    simp only [exchange,if_pos small,atom_count]
    simp [carbonCount,start,r] at small c
    omega
  · simp only [exchange,if_neg small,atom_count]
    unfold shift hstart carbonCount start r
    split <;> (try split) <;> omega

theorem exchange_atom (k v : Nat) : (molecule k).atomAt? (exchange k v) = (molecule k).atomAt? v := by
  let cs := (List.range (carbonCount k)).map (carbonSpec k)
  have len : cs.length = carbonCount k := by simp [cs]
  let hs := List.replicate (hydrogenParents k).length (AtomSpec.aliphatic .H)
  have atoms : (molecule k).atoms = cs ++ hs := rfl
  simp only [atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?,atoms]
  by_cases h : v < carbonCount k
  · have h' : exchange k v < carbonCount k := by simpa only [exchange,if_pos h] using swap_small k v h
    rw [List.getElem?_append_left (by omega : exchange k v < cs.length),List.getElem?_append_left (by omega : v<cs.length)]
    simp only [cs,List.getElem?_map,List.getElem?_range h,List.getElem?_range (swap_small k v h),Option.map_some,exchange,if_pos h,((ring_exchange k).1 v).2]
  · have large : cs.length ≤ exchange k v := by simpa [len,exchange,h] using shift_large k v (by omega)
    rw [List.getElem?_append_right large,List.getElem?_append_right (by omega : cs.length≤v)]
    have count : (molecule k).atomCount = cs.length+(hydrogenParents k).length := by simp [RawMolecule.atomCount,atoms,hs]
    have valid := bounded_exchange k v
    rw [count] at valid
    simp only [hs,List.getElem?_replicate]
    split <;> split <;> first | rfl | omega

private theorem heavy_ends (k : Nat) (b : RawBond) (hb : b ∈ carbonBonds k) :
    b.source < carbonCount k ∧ b.target < carbonCount k := by
  have all : (blocks k).all (fun b => decide (b.source < carbonCount k ∧ b.target < carbonCount k)) := by
    simp [blocks,between,fromVertex,straight,edge,List.all_map,List.all_eq_true,Function.comp_def,
      carbonCount,start,r,far,TetraStereo.Examples.CumuleneRingFamily.donor,fork]
    repeat' first | (intro h) | apply And.intro
    all_goals omega
  exact of_decide_eq_true (List.all_eq_true.mp all b (carbon_blocks k ▸ hb))

private theorem pairs_eq (a h n : Nat) : hPairs a h n = (List.range n).flatMap (fun j =>
    [edge .single (a+j) (h+2*j),edge .single (a+j) (h+2*j+1)]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hPairs,ih,List.range_succ]

private theorem index_perm (k : Nat) :
    ((List.range (4*r k)).map (shift 0 (r k))).Perm (List.range (4*r k)) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range).map (Function.Involutive.injective (twice 0 (r k)))) List.nodup_range).mpr
  intro x
  simp only [List.mem_range,List.mem_map]
  have inside (j : Nat) (hj : j < 4*r k) : shift 0 (r k) j < 4*r k := by
    unfold shift; split <;> (try split) <;> omega
  constructor
  · rintro ⟨j,hj,rfl⟩; exact inside _ hj
  · intro hx; exact ⟨_,inside _ hx,twice _ _ _⟩

private theorem paired_c (k j : Nat) (hj : j < 4*r k) :
    exchange k (start k 0+j) = start k 0+shift 0 (r k) j := by
  simp [exchange,swapArm,shift,carbonCount,start,r] at *
  split_ifs <;> omega

private theorem paired_h (k j e : Nat) (hj : j < 4*r k) (he : e<2) :
    exchange k (hstart k+2*j+e) = hstart k+2*shift 0 (r k) j+e := by
  simp [exchange,shift,hstart,r] at *
  split_ifs <;> omega

private theorem hydrogen_exchange (k : Nat) :
    ((writtenH k).map (relabelBond (exchange k))).Perm (writtenH k) := by
  rw [hydrogen_blocks]
  simp only [List.map_append]
  have fixed (v : Nat) (hc : v < start k 0 ∨ start k 2 ≤ v) (hh : v < hstart k ∨ hstart k+4*r k ≤ v) :
      exchange k v = v := by
    unfold exchange swapArm shift
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split <;> (repeat' split) <;> simp [start] at * <;> omega
  have head : (hydrogenBondsAt (carbonCount k) 0 (headH k)).map (relabelBond (exchange k)) =
      hydrogenBondsAt (carbonCount k) 0 (headH k) := by
    simp (disch := (simp [start,r,carbonCount,hstart,far,TetraStereo.Examples.CumuleneRingFamily.donor] <;> omega))
      [hydrogenBondsAt,headH,List.zipIdx,relabelBond,edge,fixed]
  have tail : (hydrogenBondsAt (carbonCount k) (5+2*(4*r k)) (tailH k)).map (relabelBond (exchange k)) =
      hydrogenBondsAt (carbonCount k) (5+2*(4*r k)) (tailH k) := by
    simp only [hydrogenBondsAt,tailH,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,relabelBond,edge,List.cons.injEq,RawBond.mk.injEq]
    repeat' apply And.intro
    all_goals first | trivial | rfl | (apply fixed <;> simp [start,r,carbonCount,hstart] <;> omega)
  rw [head,tail,pairs_eq]
  apply List.Perm.append_right
  apply List.Perm.append_left
  let group := fun j => [edge .single (start k 0+j) (hstart k+2*j),edge .single (start k 0+j) (hstart k+2*j+1)]
  change ((List.range (4*r k)).flatMap group |>.map _).Perm _
  have same (j : Nat) (hj : j ∈ List.range (4*r k)) :
      (group j).map (relabelBond (exchange k)) = group (shift 0 (r k) j) := by
    have h := List.mem_range.mp hj
    simp only [group,List.map_cons,List.map_nil,relabelBond,edge,paired_c k j h,
      paired_h k j 1 h (by decide)]
    rw [show exchange k (hstart k+2*j) = hstart k+2*shift 0 (r k) j from paired_h k j 0 h (by decide)]
  rw [List.map_flatMap,List.flatMap_congr same]
  simpa only [List.flatMap_map,Function.comp_def] using (index_perm k).flatMap_right group

theorem exchange_bonds (k : Nat) :
    ((molecule k).bonds.map (relabelBond (exchange k))).Perm (molecule k).bonds := by
  change ((carbonBonds k ++ writtenH k).map _).Perm _
  rw [List.map_append]
  apply List.Perm.append _ (hydrogen_exchange k)
  apply (List.Perm.of_eq _).trans (ring_exchange k).2.1
  apply List.map_congr_left
  intro b hb
  obtain ⟨lo,hi⟩ := heavy_ends k b hb
  simp [relabelBond,exchange,lo,hi]

def exchangeNode (k : Nat) (n : CanonicalBranchNode) : CanonicalBranchNode :=
  {n with atom := exchange k n.atom, parent := exchange k n.parent, history := n.history.map (exchange k)}

private theorem row_exchange (k v : Nat) :
    ((row k v).map (fun b => (exchange k b.1,b.2))).Perm (row k (exchange k v)) := by
  have inj := (exchange_involutive k).injective
  have step (b : RawBond) : incident (exchange k v) (relabelBond (exchange k) b) =
      (incident v b).map (fun x => (exchange k x.1,x.2)) := by
    simp [incident,relabelBond,inj.eq_iff]
    split <;> (try split) <;> rfl
  have perm := (exchange_bonds k).filterMap (incident (exchange k v))
  simpa only [← full_row,List.filterMap_map,List.map_filterMap,Function.comp_def,step] using perm

private theorem history_index (k v : Nat) (vs : List Nat) :
    firstNatIndex? (exchange k v) (vs.map (exchange k)) = firstNatIndex? v vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [firstNatIndex?,(exchange_involutive k).injective.eq_iff,ih]

theorem exchange_children (k : Nat) (n : CanonicalBranchNode) :
    (((molecule k).canonicalChildren n).map (exchangeNode k)).Perm ((molecule k).canonicalChildren (exchangeNode k n)) := by
  let f : Nat × Nat → Nat × Nat := fun x => (exchange k x.1,x.2)
  have finj : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change (exchange k x,a) = (exchange k y,b) at h
    exact Prod.ext ((exchange_involutive k).injective (congrArg Prod.fst h)) (show a = b from congrArg (fun p : Nat × Nat => p.2) h)
  have seed (p : Nat × ParsedBondKind) : (seeds p).map f = seeds (exchange k p.1,p.2) := by
    simp [seeds,f,List.map_map,Function.comp_def]
  have perm := (row_exchange k n.atom).flatMap_right seeds
  simp only [List.flatMap_map,← seed,← List.map_flatMap] at perm
  have rem := perm.erase (f (n.parent,0))
  rw [← List.map_erase finj] at rem
  rw [children_eq,children_eq]
  dsimp only [successors]
  have role : (exchangeNode k n).forcedLeaf = n.forcedLeaf := rfl
  rw [role]
  split
  · exact List.Perm.nil
  · let build := fun (p : CanonicalBranchNode) (w : Nat × Nat) => (⟨w.1,p.atom,w.1::p.history,
        if w.2 != 0 then .multipleBondDuplicate p.depth else if p.history.contains w.1 then
          .ringDuplicate (canonicalHistoryDistance p w.1) else .realAtom⟩ : CanonicalBranchNode)
    have lift (w : Nat × Nat) : exchangeNode k (build n w) = build (exchangeNode k n) (f w) := by
      simp [build,f,exchangeNode,CanonicalBranchNode.depth,canonicalHistoryDistance,← List.map_reverse,history_index,(exchange_involutive k).injective.eq_iff]
    change (((((row k n.atom).flatMap seeds).erase (n.parent,0)).map (build n)).map (exchangeNode k)).Perm
      (List.map (build (exchangeNode k n)) _)
    simpa only [List.map_map,Function.comp_def,lift] using rem.map (build (exchangeNode k n))

theorem exchange_terminal (k : Nat) (n : CanonicalBranchNode) :
    (molecule k).canonicalTerminal n = (molecule k).canonicalTerminal (exchangeNode k n) := by
  have len := (exchange_children k n).length_eq
  rw [List.length_map] at len
  have empty (l : List CanonicalBranchNode) : l.isEmpty = (l.length == 0) := by cases l <;> rfl
  simp only [canonicalTerminal,show (exchangeNode k n).forcedLeaf = n.forcedLeaf from rfl,empty,len]

open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private no_mancude from TetraStereo.Examples.CumuleneRingSortedTrees

theorem exchange_root (k : Nat) (n : CanonicalBranchNode) (l u : Bool) (a b : CanonicalBranchKey)
    (left : (molecule k).canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation n l = some a)
    (right : (molecule k).canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (exchangeNode k n) u = some b) :
    mapCanonicalAtomicLayers a.rule1a = mapCanonicalAtomicLayers b.rule1a ∧ a.rule1b = b.rule1b ∧ a.rule2 = b.rule2 := by
  have z (v : Nat) : (molecule k).atomZAt (exchange k v) = (molecule k).atomZAt v := by simp [atomZAt,exchange_atom]
  have mass (v : Nat) : (molecule k).atomMassAt (exchange k v) = (molecule k).atomMassAt v := by simp [atomMassAt,atomMassAt?,exchange_atom]
  have label : (molecule k).canonicalRule1aLabelAuthoritative? (exchangeNode k n) =
      (molecule k).canonicalRule1aLabelAuthoritative? n := by
    cases h : n.provenance <;> simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,no_mancude,
      containsUndirectedEdge,exchangeNode,h,z]
  have distance : representedRule1bObservation (exchangeNode k n) = representedRule1bObservation n := by
    cases h : n.provenance <;> simp [representedRule1bObservation,exchangeNode,CanonicalBranchNode.depth,
      Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,← List.map_reverse,history_index,h]
  unfold canonicalRootKeyAuthoritativeWithRule1b? at left right
  rw [label,distance] at right
  obtain ⟨az,ha,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨dist,hd,hk⟩ := Option.bind_eq_some_iff.mp rest
  cases hk
  simp only [ha,hd,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at right
  subst b
  simp [exchangeNode,mass]

theorem exchange_root_arm (k : Nat) : exchangeNode k (canonicalRoot 0 (start k 0)) = canonicalRoot 0 (start k 1) := by
  simp [exchangeNode,canonicalRoot,exchange,swapArm,carbonCount,start,r]
  omega


end TetraStereo.Examples.CumuleneRingFamily.RawTrees
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.exchange_bonds
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.exchange_atom

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.exchange_children
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.exchange_root
