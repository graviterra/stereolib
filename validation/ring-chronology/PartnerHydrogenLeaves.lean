import PartnerHydrogenChildren
import Mathlib.Data.List.Nodup

/-! From written hydrogen ownership to the real occurrence and its complete
Rule 1a contribution in the donor reader, for arbitrary incoming histories. -/
namespace PartnerHydrogenLeaves
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerHydrogenInventory PartnerRingTopology PartnerDepth.Molecules
open private source_bounds from PartnerHydrogenChildren
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private source children remoteDistance component? from TetraStereo.Engine.RingAlkeneAuxiliary

private def touches (v : Nat) (e : RawBond) := e.source == v || e.target == v

private theorem allocated_shape (ks : List Nat) (owner base : Nat) {e : RawBond}
    (member : e ∈ allocated owner base ks) : e.source < owner+ks.length ∧ e.kind = .single := by
  induction ks generalizing owner base with
  | nil => simp [allocated] at member
  | cons k ks ih =>
    rw [allocated,List.mem_append] at member
    rcases member with first|later
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp first
      simp
    · obtain ⟨bound,kind⟩ := ih _ _ later
      exact ⟨by simp; omega,kind⟩

private theorem target_singleton (es : List RawBond) (h : RawBond)
    (nd : (es.map RawBond.target).Nodup) (mem : h ∈ es) :
    es.filter (fun e => e.target == h.target) = [h] := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|later
    · have empty : es.filter (fun e => e.target == h.target) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have ne : e.target ≠ h.target := fun eq => absent (List.mem_map.mpr ⟨e,he,eq⟩)
        simp [ne]
      simp [empty]
    · have ne : a.target ≠ h.target := fun eq => absent (List.mem_map.mpr ⟨h,later,eq.symm⟩)
      simp [ne,ih tail later]

private theorem count_length (n : Nat) (once high : Bool) :
    (counts n once high).length = 8*n+35 := by
  simpa only [counts,List.length_map,List.length_range,(heavy_counts n once high).1] using
    congrArg List.length (all_counts n once high).symm

/-- At any scheduled index, exactly one incident bond survives, including
multiplicity and either possible orientation of a written bond. -/
theorem incident (n : Nat) (once high : Bool) (v j : Nat) (old : v < 8*n+35)
    (slot : j < (counts n once high).getD v 0) :
    let h := 8*n+35+((counts n once high).take v).sum+j
    (molecularGraph n once high).bonds.filter (touches h) = [⟨v,h,.single⟩] := by
  let base := 8*n+35
  let hs := counts n once high
  let h := base+(hs.take v).sum+j
  let edge : RawBond := ⟨v,h,.single⟩
  have fresh : base ≤ h := by dsimp [h]; omega
  have len : hs.length = base := count_length ..
  have mem : edge ∈ allocated 0 base hs := by
    have hit := owner_batch hs 0 base v (by omega)
    simp only [Nat.zero_add] at hit
    have into : edge ∈ (allocated 0 base hs).filter (fun e => e.source == v) := by
      rw [hit]
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr slot,rfl⟩
    exact (List.mem_filter.mp into).1
  have onlyOld : (skeleton n once high).bonds.filter (touches h) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have ⟨a,b⟩ := source_bounds _ _ _ _ he
    dsimp [base] at fresh
    simp [touches,show e.source ≠ h by omega,show e.target ≠ h by omega]
  have onlyNew : (allocated 0 base hs).filter (touches h) = [edge] := by
    have nd : ((allocated 0 base hs).map RawBond.target).Nodup := by
      rw [allocated_targets]; exact List.nodup_range' 1
    rw [← target_singleton _ edge nd mem]
    apply List.filter_congr
    intro e he
    have a := (allocated_shape _ _ _ he).1
    simp [touches,edge,show e.source ≠ h by omega]
  have perm := (family_bonds n once high).filter (touches h)
  rw [List.filter_append,onlyOld,onlyNew,List.nil_append] at perm
  exact List.perm_singleton.mp perm

private def seeds (m : RawMolecule) (p : CanonicalBranchNode) (e : RawBond) : List (Nat × Nat) :=
  let next := if e.source == p.atom then some e.target else if e.target == p.atom then some e.source else none
  match next with
  | none => []
  | some a => (List.range (m.canonicalBondOrder p a)).map fun i => (a,i)

private theorem single_order (m : RawMolecule) (v h : Nat) (ne : v ≠ h)
    (inc : m.bonds.filter (touches h) = [⟨v,h,.single⟩]) : m.bondOrder v h = 1 := by
  have only (e : RawBond) (he : e ∈ m.bonds) (atH : touches h e = true) :
      e = ⟨v,h,.single⟩ := by
    have mem := List.mem_filter.mpr ⟨he,atH⟩
    rw [inc] at mem
    simpa using mem
  have edge : (⟨v,h,.single⟩ : RawBond) ∈ m.bonds := by
    have mem : (⟨v,h,.single⟩ : RawBond) ∈ m.bonds.filter (touches h) := by simp [inc]
    exact (List.mem_filter.mp mem).1
  have pos := (m.bondOrder_pos_iff_exists_bond ne).mpr
    ⟨_,edge,by simp [RawBond.connects]⟩
  have limit (a b : Nat) (meets : a = h ∨ b = h) : m.directedBondOrder a b ≤ 1 := by
    have fold (es : List RawBond) (sub : ∀ e ∈ es, e ∈ m.bonds) (acc : Nat) (ok : acc ≤ 1) :
        es.foldl (fun k e => if e.directedConnects a b then max k e.kind.order else k) acc ≤ 1 := by
      induction es generalizing acc with
      | nil => exact ok
      | cons e es ih =>
        apply ih (fun q hq => sub q (List.mem_cons_of_mem _ hq))
        dsimp only
        split
        next link =>
          obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp link
          have touch : touches h e = true := by
            rcases meets with rfl|rfl <;> simp_all [touches]
          rw [only e (sub _ (by simp)) touch]
          simpa [ParsedBondKind.order] using ok
        next => exact ok
    exact fold _ (fun _ a => a) 0 (by decide)
  have a := limit v h (.inr rfl)
  have b := limit h v (.inl rfl)
  unfold bondOrder at pos ⊢
  rw [if_neg ne] at pos ⊢
  exact Nat.le_antisymm (max_le a b) pos

private theorem canonical_single (m : RawMolecule) (p : CanonicalBranchNode) (a : Nat)
    (order : m.bondOrder p.atom a = 1) : m.canonicalBondOrder p a = 1 := by
  unfold canonicalBondOrder
  split <;> simp [order]

private theorem seeds_incident (m : RawMolecule) (p : CanonicalBranchNode) (es : List RawBond) :
    es.flatMap (seeds m p) = (es.filter (touches p.atom)).flatMap (seeds m p) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases left : e.source = p.atom <;> by_cases right : e.target = p.atom <;>
      simp [seeds,touches,left,right,ih]

/-- A singly bonded pendant atom reached from its unique parent contributes
no children, for every construction history. -/
theorem pendant_ends (m : RawMolecule) (v h : Nat) (hist : List Nat) (ne : v ≠ h)
    (inc : m.bonds.filter (touches h) = [⟨v,h,.single⟩]) :
    m.canonicalChildren ⟨h,v,hist,.realAtom⟩ = [] := by
  let node : CanonicalBranchNode := ⟨h,v,hist,.realAtom⟩
  have ord := single_order m v h ne inc
  have rev : m.bondOrder h v = 1 := by simpa [bondOrder,ne,Ne.symm ne,max_comm] using ord
  have canon := canonical_single m node v rev
  have cut := seeds_incident m node m.bonds
  change _ = (m.bonds.filter (touches h)).flatMap _ at cut
  rw [inc] at cut
  change (if node.forcedLeaf then [] else (eraseCanonicalParentCopy v (m.bonds.flatMap (seeds m node))).map _) = []
  simp [cut,seeds,node,ne,canon,eraseCanonicalParentCopy,CanonicalBranchNode.forcedLeaf] at *

private theorem erase_elsewhere (xs : List (Nat × Nat)) (p h : Nat) (other : p ≠ h) :
    (eraseCanonicalParentCopy p xs).filter (fun s => s.1 == h) =
      xs.filter (fun s => s.1 == h) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    unfold eraseCanonicalParentCopy
    split
    next cut =>
      have eq : s.1 = p := eq_of_beq (Bool.and_eq_true_iff.mp cut).1
      simp [eq,other]
    next => simp [List.filter_cons,ih]

private theorem seeds_to (m : RawMolecule) (p : CanonicalBranchNode) (h : Nat) (es : List RawBond) :
    (es.flatMap (seeds m p)).filter (fun s => s.1 == h) =
      ((es.filter (touches h)).flatMap (seeds m p)).filter (fun s => s.1 == h) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases touching : touches h e = true
    · simp [touching,ih]
    · have endpoints : e.source ≠ h ∧ e.target ≠ h := by simpa [touches] using touching
      have noSeed : (seeds m p e).filter (fun s => s.1 == h) = [] := by
        by_cases l : e.source = p.atom <;> by_cases r : e.target = p.atom <;>
          simp_all [seeds,List.filter_map,Function.comp_def]
      simp [touching,noSeed,ih]

/-- A fresh pendant neighbour occurs exactly once. Its identity and
history are preserved even when other branches contain ring duplicates. -/
theorem pendant_child (m : RawMolecule) (p : CanonicalBranchNode) (h : Nat)
    (live : p.forcedLeaf = false) (distinct : p.atom ≠ h) (other : p.parent ≠ h)
    (newAtom : h ∉ p.history) (inc : m.bonds.filter (touches h) = [⟨p.atom,h,.single⟩]) :
    (m.canonicalChildren p).filter (fun q => q.atom == h) =
      [⟨h,p.atom,h::p.history,.realAtom⟩] := by
  have ord := canonical_single m p h (single_order _ _ _ distinct inc)
  have hit := seeds_to m p h m.bonds
  rw [inc] at hit
  have one : ((m.canonicalChildCopies p).filter fun s => s.1 == h) = [(h,0)] := by
    change (eraseCanonicalParentCopy p.parent (m.bonds.flatMap (seeds m p))).filter _ = _
    rw [erase_elsewhere _ _ _ other,hit]
    simp [seeds,ord]
  rw [expand m p live,List.filter_map]
  change ((m.canonicalChildCopies p).filter (fun s => s.1 == h)).map (child p) = _
  simp [one,child,newAtom]

private theorem below_total (ks : List Nat) (v j : Nat) (hv : v < ks.length) (hj : j < ks.getD v 0) :
    (ks.take v).sum+j < ks.sum := by
  induction ks generalizing v with
  | nil => simp at hv
  | cons k ks ih =>
    cases v with
    | zero => simp at hj ⊢; omega
    | succ v =>
      have later := ih v (by simpa using hv) (by simpa using hj)
      simp only [List.take_succ_cons,List.sum_cons]
      omega

/-- Each booked hydrogen contributes one real child and one Rule 1a label
to the actual directed component. The owner history may have arbitrary
length. The result permits any comparison depth and any incoming cut tree. -/
theorem scheduled_reader (n : Nat) (once high : Bool) (p : CanonicalBranchNode) (j : Nat)
    (live : p.forcedLeaf = false) (old : p.atom < 8*n+35) (parent : p.parent < 8*n+35)
    (history : ∀ a ∈ p.history, a < 8*n+35) (slot : j < (counts n once high).getD p.atom 0)
    (treeFuel fuel depth : Nat) (back : CanonicalSourceTree) :
    let m := molecularGraph n once high
    let h := 8*n+35+((counts n once high).take p.atom).sum+j
    let leaf : CanonicalBranchNode := ⟨h,p.atom,h::p.history,.realAtom⟩
    let t := CanonicalSourceTree.node leaf .nil
    (m.canonicalChildren p).filter (fun q => q.atom == h) = [leaf] ∧
      m.canonicalChildren leaf = [] ∧ RingCoreCopies.occurrenceTree? m treeFuel leaf = some t ∧
      ∃ k, component? m remoteDistance (fun _ _ _ => some none) (fuel+1) depth back t none = some k ∧
        k.constitutional.rule1a = [[([],⟨1,1⟩)]] := by
  let m := molecularGraph n once high
  let h := 8*n+35+((counts n once high).take p.atom).sum+j
  let leaf : CanonicalBranchNode := ⟨h,p.atom,h::p.history,.realAtom⟩
  have fresh : 8*n+35 ≤ h := by dsimp [h]; omega
  have ne : p.atom ≠ h := by omega
  have inc := incident n once high p.atom j old slot
  have total := hydrogen_total n once high
  rw [all_counts] at total
  change (counts n once high).sum = _ at total
  have upper := below_total _ _ j ((count_length n once high).symm ▸ old) slot
  have inside : h < m.atomCount := by rw [show m.atomCount = _ from expanded_size n once high]; dsimp [h]; omega
  have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le (skeleton n once high) h
    (by rwa [(heavy_counts n once high).1]) inside
  have z : m.atomZAt h = 1 := by
    change (skeleton n once high).withExplicitHydrogens.atomZAt h = 1
    simp [atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  have ends : m.canonicalChildren leaf = [] := pendant_ends m _ _ _ ne inc
  refine ⟨pendant_child m p h live ne (by omega) (fun mem => (Nat.not_lt_of_ge fresh) (history h mem)) inc,
    ends,?_,?_⟩
  · change RingCoreCopies.occurrenceTree? m treeFuel leaf = some (.node leaf .nil)
    cases treeFuel <;> simp [RingCoreCopies.occurrenceTree?,canonicalTerminal,ends,CanonicalSourceForest.ofList]
  · have root : ∃ r, m.canonicalRootKeyAuthoritativeWithRule1b? (remoteDistance depth) leaf true = some r ∧
          r.rule1a = [[([],⟨1,1⟩)]] := by
        simp [canonicalRootKeyAuthoritativeWithRule1b?,canonicalRule1aLabelAuthoritative?,remoteDistance,
          CanonicalBranchNode.forcedLeaf,leaf,z]
    obtain ⟨r,hr,row⟩ := root
    change ∃ k, component? m _ _ _ _ _ (.node leaf .nil) _ = some k ∧ _
    simp [component?,children,source,CanonicalSourceForest.toList,hr,assembleCanonicalRule3Key,
      assembleCanonicalBranchKey,sortCanonicalRule3Keys,mergeCanonicalAtomicChildren,canonicalChildLayerCount,row]

private theorem is_slot (n : Nat) (once high : Bool) (p q : CanonicalBranchNode)
    (live : p.forcedLeaf = false) (old : p.atom < 8*n+35) (fresh : 8*n+35 ≤ q.atom)
    (observed : q ∈ (molecularGraph n once high).canonicalChildren p) :
    ∃ j < (counts n once high).getD p.atom 0,
      q.atom = 8*n+35+((counts n once high).take p.atom).sum+j := by
  let m := molecularGraph n once high
  rw [expand m p live] at observed
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp observed
  have ⟨e,he,ends,_⟩ := m.canonicalChildCopies_source p s hs
  change 8*n+35 ≤ s.1 at fresh
  have bound : e.source < 8*n+35 := by
    have whereFrom := (family_bonds n once high).mem_iff.mp he
    rcases List.mem_append.mp whereFrom with oldEdge|newEdge
    · exact (source_bounds _ _ _ _ oldEdge).1
    · simpa only [Nat.zero_add,count_length] using (allocated_shape _ _ _ newEdge).1
  have eq : e.source = p.atom ∧ e.target = s.1 := ends.resolve_right (by omega)
  have owned := local_hydrogens n once high p.atom old
  have hit := owned.mem_iff.mp (List.mem_filter.mpr ⟨he,by simp [eq.1,eq.2,fresh]⟩)
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp hit
  exact ⟨j,List.mem_range.mp hj,eq.2.symm.trans (congrArg RawBond.target ej).symm⟩

private def realChild (p : CanonicalBranchNode) (h : Nat) : CanonicalBranchNode :=
  ⟨h,p.atom,h::p.history,.realAtom⟩

/-- The entire fresh-hydrogen sublist of an actual child expansion, with
identities and multiplicities. This applies at the root and at all real
occurrences with heavy parent and heavy-only history in either direction. -/
theorem all_children (n : Nat) (once high : Bool) (p : CanonicalBranchNode)
    (live : p.forcedLeaf = false) (old : p.atom < 8*n+35) (parent : p.parent < 8*n+35)
    (history : ∀ a ∈ p.history, a < 8*n+35) :
    let first := 8*n+35+((counts n once high).take p.atom).sum
    let num := (counts n once high).getD p.atom 0
    (((molecularGraph n once high).canonicalChildren p).filter fun q => 8*n+35 ≤ q.atom).Perm
      ((List.range' first num).map (realChild p)) := by
  let base := 8*n+35
  let first := base+((counts n once high).take p.atom).sum
  let num := (counts n once high).getD p.atom 0
  let m := molecularGraph n once high
  let written := (List.range' first num).map (realChild p)
  let seen := (m.canonicalChildren p).filter fun q => base ≤ q.atom
  change seen.Perm written
  apply List.perm_iff_count.mpr
  intro q
  let same := fun a : CanonicalBranchNode => a.atom == q.atom
  have keep : same q = true := by simp [same]
  rw [← List.count_filter (l := seen) keep,← List.count_filter (l := written) keep]
  suffices seen.filter same = written.filter same by rw [this]
  by_cases interval : first ≤ q.atom ∧ q.atom < first+num
  · let j := q.atom-first
    have slot : j < num := by dsimp [j]; omega
    have id : first+j = q.atom := by dsimp [j]; omega
    have newAtom : base ≤ q.atom := by dsimp [first] at interval; omega
    have exactOne := pendant_child m p (first+j) live (by omega) (by omega)
      (fun mem => by have := history _ mem; dsimp [base] at newAtom; omega)
      (incident n once high p.atom j old slot)
    rw [id] at exactOne
    have seenOne : seen.filter same = [realChild p q.atom] := by
      rw [show seen.filter same = (m.canonicalChildren p).filter same by
            unfold seen; rw [List.filter_filter]; apply List.filter_congr
            intro x _; by_cases hx : x.atom = q.atom <;> simp [same,hx,newAtom]]
      exact exactOne
    rw [seenOne]
    have nums : (List.range' first num).filter (fun a => a == q.atom) = [q.atom] := by
      have distinct := List.nodup_range' (s := first) (n := num) 1
      have mem := List.mem_range'_1.mpr interval
      have amount : (List.range' first num).count q.atom = 1 := List.count_eq_one_of_mem distinct mem
      simp [List.filter_beq,amount]
    unfold written
    rw [List.filter_map]
    change _ = ((List.range' first num).filter (fun a => a == q.atom)).map _
    simp [nums]
  · have emptySeen : seen.filter same = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨obs,fresh⟩ := List.mem_filter.mp hx
      obtain ⟨j,hj,id⟩ := is_slot n once high p x live old (of_decide_eq_true fresh) obs
      change x.atom = first+j at id
      change j < num at hj
      simp [same,show x.atom ≠ q.atom by omega]
    rw [emptySeen]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have bound := List.mem_range'_1.mp ha
    simp [same,realChild,show a ≠ q.atom by omega]

open private realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private arm_edges bound from PartnerRingTopology
open private Block.counts from PartnerHydrogenInventory

private theorem visited (xs : List Nat) (p : CanonicalBranchNode) (here : p.atom ∈ p.history)
    (prior : p.parent ∈ p.history) :
    (xs.foldl realStep p).atom ∈ (xs.foldl realStep p).history ∧
      (xs.foldl realStep p).parent ∈ (xs.foldl realStep p).history := by
  induction xs generalizing p with
  | nil => exact ⟨here,prior⟩
  | cons x xs ih =>
    exact ih (realStep p x) (by simp [realStep]) (by simp [realStep,here])

/-- Both actual ring itineraries at all lengths encounter the same physical
hydrogen at the shared donor. Its occurrence history records the selected
arm, and the whole hydrogen sublist is a singleton. -/
theorem donor (n : Nat) (once high right : Bool) (treeFuel fuel depth : Nat) (back : CanonicalSourceTree) :
    let m := molecularGraph n once high
    let h := 8*n+35
    ∃ d : CanonicalBranchNode, RingChemicalPriority.occurrence? m (0 :: arm n right ++ [2]) = some d ∧
      d.history = 2 :: (arm n right).reverse ++ [0] ∧ d.depth = n+5 ∧
      let leaf := realChild d h
      leaf.depth = n+6 ∧ (m.canonicalChildren d).filter (fun q => h ≤ q.atom) = [leaf] ∧
        RingCoreCopies.occurrenceTree? m treeFuel leaf = some (.node leaf .nil) ∧
        ∃ k, component? m remoteDistance (fun _ _ _ => some none) (fuel+1) depth back
          (.node leaf .nil) none = some k ∧ k.constitutional.rule1a = [[([],⟨1,1⟩)]] := by
  obtain ⟨d,occ,atD,realD,pathD,depthD,_⟩ := donor_and_return_depth n once high right
  have simple : (0 :: arm n right ++ [2]).Nodup := by
    cases right <;> simp [arm,start,List.nodup_append,List.nodup_range'] <;> grind
  have reach := RawRingClosure.real_itinerary (molecularGraph n once high) 0 _ (bound ..) simple
    (arm_edges n once high right)
  have same := Option.some.inj (occ.symm.trans reach)
  have prior : d.parent ∈ d.history := by
    rw [same]
    exact (visited _ _ (by simp [canonicalCenterRoot]) (by simp [canonicalCenterRoot])).2
  have history : ∀ a ∈ d.history, a < 8*n+35 := by
    rw [pathD]
    intro a mem
    cases right <;> simp [arm,start,List.mem_range'_1] at mem <;> omega
  have live : d.forcedLeaf = false := by simp [CanonicalBranchNode.forcedLeaf,realD]
  have num : (counts n once high).getD d.atom 0 = 1 := by
    rw [atD]
    simp [counts,blocks,Block.counts,List.replicate_succ]
  have pre : ((counts n once high).take d.atom).sum = 0 := by
    rw [atD]
    simp [counts,blocks,Block.counts,List.replicate_succ]
  have heavy : d.atom < 8*n+35 := by rw [atD]; omega
  have total := all_children n once high d live heavy (history _ prior) history
  have read := scheduled_reader n once high d 0 live heavy (history _ prior) history (by omega)
    treeFuel fuel depth back
  simp only [num,pre,Nat.add_zero,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil] at total
  simp only [pre,Nat.add_zero] at read
  have level : (realChild d (8*n+35)).depth = n+6 := by
    simp [realChild,CanonicalBranchNode.depth,pathD,arm]
  exact ⟨d,occ,pathD,depthD,level,List.perm_singleton.mp total,read.2.2.1,read.2.2.2⟩

open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Trace the donor in each target-copy projection, then read its complete
hydrogen contribution from the actual tree. -/
private def inspect (m : RawMolecule) (n : Nat) (right : Bool) (root : CanonicalSourceTree) : Bool := Id.run do
  let mut atNode := root
  let route : List Nat := PartnerRingTopology.arm n right ++ [2]
  for a in route do
    let [next] := (children atNode).filter (fun t => (source t).atom == a && !(source t).forcedLeaf)
      | return false
    atNode := next
  let h := 8*n+35
  let hist := 2 :: (arm n right).reverse ++ [0]
  if (source atNode).history != hist then return false
  let [leaf] := (children atNode).filter (fun t => h ≤ (source t).atom) | return false
  let expected : CanonicalBranchNode := ⟨h,2,h::hist,.realAtom⟩
  if source leaf != expected || (source leaf).depth != n+6 || !(children leaf).isEmpty then return false
  let some key := component? m remoteDistance (fun _ _ _ => some none) 1 (n+6) atNode leaf none
    | return false
  return key.constitutional.rule1a == [[([],⟨1,1⟩)]]

private def replay : IO Unit := do
  for n in [0,1,2,3,5,8] do
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some whole := comparisonRoot? m 0 | throw (IO.userError "missing comparison tree")
        let edge := RingCoreCopies.joins [(0,1)]
        for counted in [false,true] do
          let t := RingCoreCopies.project edge (fun a b => counted && edge a b) whole
          for right in [false,true] do
            unless inspect m n right t do throw (IO.userError s!"failed n={n} once={once} high={high} counted={counted} right={right}")
    IO.println s!"ring={2*n+10}, donor H={8*n+35}, H depth={n+6}, 16 directed component readings"

#eval replay

end PartnerHydrogenLeaves
assert_kernel_only PartnerHydrogenLeaves.incident
assert_kernel_only PartnerHydrogenLeaves.pendant_ends
assert_kernel_only PartnerHydrogenLeaves.scheduled_reader
assert_kernel_only PartnerHydrogenLeaves.all_children
assert_kernel_only PartnerHydrogenLeaves.donor
