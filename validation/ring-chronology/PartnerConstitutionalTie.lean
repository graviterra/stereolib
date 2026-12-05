import PartnerArmExchange
import TetraStereo.Examples.CumuleneRingConstitutionalTransport

/-! A physical arm exchange transports the full comparison through Rule 2. -/
namespace PartnerConstitutionalTie
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerArmExchange PartnerRingTopology PartnerDepth.Molecules PartnerDonorBranches
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private shift from TetraStereo.Examples.CumuleneRingExchange
open private relabelBond from TetraStereo.Examples.CumuleneRingFamily
open private baseAtoms carbon from PartnerDepth
open private threshold atSite copies seeds_from_inventory from PartnerDonorBranches
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private root_inventory targetBonds from PartnerCopyForks
open private bound from PartnerRingTopology
open private ligand_key from PartnerBondReference
open private constitution? from TetraStereo.Engine.RingAlkeneAuxiliary
open private flipC fixCore from PartnerArmExchange

theorem atom (n : Nat) (once high : Bool) (v : Nat) :
    let m := molecularGraph n once high
    m.atomAt? (exchange n v) = m.atomAt? v := by
  intro m
  let raw := skeleton n once high
  have c (i : Nat) (lo : 5 ≤ i) (hi : i < 5+2*width n) :
      m.atomAt? i = some (materializedAtomSpec carbon) := by
    have endB : i < (baseAtoms n once).length := by cases once <;> simp [baseAtoms,width] at * <;> omega
    have elem : raw.atomAt? i = some carbon := by
      simp only [raw,skeleton,atomAt?,listGet?_eq_getElem?,List.append_assoc,List.getElem?_append_left endB]
      have small : i < 7+4*(n+4) := by dsimp [width] at hi; omega
      cases once <;> simp [baseAtoms,small]; grind
    exact raw.withExplicitHydrogens_atomAt?_of_lt _ _ elem
  have h (i : Nat) (lo : heavyCount n ≤ i) (hi : i < firstH n+4*width n) :
      m.atomAt? i = some (.aliphatic .H) := by
    apply RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le raw
    · exact (heavy_counts n once high).1.trans_le lo
    · rw [show raw.withExplicitHydrogens.atomCount = _ from PartnerHydrogenInventory.expanded_size n once high]
      dsimp [firstH,width,heavyCount] at hi; omega
  dsimp only [exchange,shift]
  split_ifs <;> first | rfl | (rw [c _ (by omega) (by omega),c _ (by omega) (by omega)]) |
    (rw [h _ (by dsimp [firstH,heavyCount,width] at *; omega) (by omega),h _ (by omega) (by omega)])

def node (n : Nat) (p : CanonicalBranchNode) : CanonicalBranchNode :=
  {p with atom := exchange n p.atom,parent := exchange n p.parent,history := p.history.map (exchange n)}

private def pair (n : Nat) (p : Nat × Nat) := (exchange n p.1,p.2)

private theorem inventory_perm (n : Nat) (once high : Bool) (v : Nat) :
    let m := molecularGraph n once high
    ((inventory m v).map (pair n)).Perm (inventory m (exchange n v)) := by
  intro m
  have step (b : RawBond) : atSite (exchange n v) (relabelBond (exchange n) b) = (atSite v b).map (pair n) := by
    simp only [atSite,relabelBond,(involutive n).injective.eq_iff,beq_iff_eq]
    split <;> first | rfl | (split <;> rfl)
  have perm := (exchange_bonds n once high).filterMap (atSite (exchange n v))
  simpa only [inventory,List.map_filterMap,List.filterMap_map,Function.comp_def,step] using perm

theorem bond (n : Nat) (once high : Bool) (v w : Nat) :
    let m := molecularGraph n once high
    m.bondOrder (exchange n v) (exchange n w) = m.bondOrder v w := by
  intro m
  by_cases eq : v = w
  · subst w; simp [bondOrder]
  have ne : exchange n v ≠ exchange n w := fun e => eq ((involutive n).injective e)
  have mem (k : Nat) : (exchange n w,k) ∈ inventory m (exchange n v) ↔ (w,k) ∈ inventory m v := by
    rw [← (inventory_perm n once high v).mem_iff]
    simp [pair,(involutive n).injective.eq_iff,List.mem_map,m]
  have limits (k : Nat) := (threshold m _ _ k ne).trans ((by simp only [mem] : (∃ j, (exchange n w,j) ∈ inventory m (exchange n v) ∧ k < j) ↔ _).trans (threshold m _ _ k eq).symm)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt => (Nat.lt_irrefl _) ((limits _).mp lt)))
    (Nat.le_of_not_gt (fun lt => (Nat.lt_irrefl _) ((limits _).mpr lt)))

private theorem copies_order (n : Nat) (once high : Bool) (p : CanonicalBranchNode) (a : Nat) :
    let m := molecularGraph n once high
    m.canonicalBondOrder (node n p) (exchange n a) = m.canonicalBondOrder p a := by
  intro m
  have ox (x y) : m.isTrigonalPyramidalOxidoRootEdge (exchange n x) (exchange n y) =
      m.isTrigonalPyramidalOxidoRootEdge x y := by
    unfold isTrigonalPyramidalOxidoRootEdge
    simp only [m,atom,bond]
  cases hist : p.history with
  | nil => simp [canonicalBondOrder,node,hist,m,bond]
  | cons x xs =>
    cases xs with
    | nil => simp [canonicalBondOrder,node,hist,m,bond]
    | cons y ys =>
      dsimp only [m] at ox
      have same : (exchange n a == exchange n y) = (a == y) := by
        by_cases eq : a = y <;> simp [eq,(involutive n).injective.eq_iff]
      cases ys with
      | nil => simp only [canonicalBondOrder,node,hist,List.map_cons,List.map_nil,same,m,ox y x,bond]
      | cons => simp [canonicalBondOrder,node,hist,m,bond]

private theorem idx (n v : Nat) (vs : List Nat) : firstNatIndex? (exchange n v) (vs.map (exchange n)) = firstNatIndex? v vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [firstNatIndex?,(involutive n).injective.eq_iff,ih]

theorem children (n : Nat) (once high : Bool) (p : CanonicalBranchNode) :
    let m := molecularGraph n once high
    ((m.canonicalChildren p).map (node n)).Perm (m.canonicalChildren (node n p)) := by
  intro m
  have inj : Function.Injective (pair n) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    change (exchange n x,i) = (exchange n y,j) at e
    exact Prod.ext ((involutive n).injective (congrArg Prod.fst e)) (show i = j from congrArg Prod.snd e)
  have seeds (e : Entry) : (copies m p e).map (pair n) = copies m (node n p) (pair n e) := by
    simp [copies,pair,List.map_map,Function.comp_def,m,copies_order]
  have perm := (inventory_perm n once high p.atom).flatMap_right (copies m (node n p))
  simp only [List.flatMap_map,← seeds,← List.map_flatMap] at perm
  have rem := perm.erase (pair n (p.parent,0))
  rw [← List.map_erase inj] at rem
  have lift (e : Entry) : node n (child p e) = child (node n p) (pair n e) := by
    simp [node,child,pair,CanonicalBranchNode.depth,canonicalHistoryDistance,← List.map_reverse,idx,(involutive n).injective.eq_iff]
  cases leaf : p.forcedLeaf with
  | true => simp [canonicalChildren,show (node n p).forcedLeaf = p.forcedLeaf from rfl,leaf]
  | false =>
    rw [expand m p leaf,expand m (node n p) (show (node n p).forcedLeaf = false from leaf),seeds_from_inventory,seeds_from_inventory]
    simpa only [List.map_map,Function.comp_def,lift] using rem.map (child (node n p))

theorem terminal (n : Nat) (once high : Bool) (p : CanonicalBranchNode) :
    let m := molecularGraph n once high
    m.canonicalTerminal p = m.canonicalTerminal (node n p) := by
  have len := (children n once high p).length_eq
  rw [List.length_map] at len
  have empty (l : List CanonicalBranchNode) : l.isEmpty = (l.length == 0) := by cases l <;> rfl
  simp only [canonicalTerminal,show (node n p).forcedLeaf = p.forcedLeaf from rfl,empty,len]

private theorem localKey (n : Nat) (once high : Bool) (p : CanonicalBranchNode) (l u : Bool) (a b : CanonicalBranchKey)
    (left : (molecularGraph n once high).canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation p l = some a)
    (right : (molecularGraph n once high).canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (node n p) u = some b) :
    mapCanonicalAtomicLayers a.rule1a = mapCanonicalAtomicLayers b.rule1a ∧ a.rule1b = b.rule1b ∧ a.rule2 = b.rule2 := by
  let m := molecularGraph n once high
  have z (v) : m.atomZAt (exchange n v) = m.atomZAt v := by simp [m,atomZAt,atom]
  have mass (v) : m.atomMassAt (exchange n v) = m.atomMassAt v := by simp [m,atomMassAt,atomMassAt?,atom]
  have label : m.canonicalRule1aLabelAuthoritative? (node n p) = m.canonicalRule1aLabelAuthoritative? p := by
    cases tag : p.provenance <;> simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,
      m,PartnerForkLabels.no_resonance_edges,containsUndirectedEdge,node,tag,atomZAt,atom]
  have distance : representedRule1bObservation (node n p) = representedRule1bObservation p := by
    cases tag : p.provenance <;> simp [representedRule1bObservation,node,CanonicalBranchNode.depth,
      Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,← List.map_reverse,idx,tag]
  change m.canonicalRootKeyAuthoritativeWithRule1b? _ _ _ = _ at left right
  unfold canonicalRootKeyAuthoritativeWithRule1b? at left right
  rw [label,distance] at right
  obtain ⟨az,ha,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨dist,hd,hk⟩ := Option.bind_eq_some_iff.mp rest
  cases hk
  simp only [ha,hd,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at right
  subst b
  simp [node,mass]

theorem root_swap (n : Nat) : node n (canonicalRoot 0 (start n false)) = canonicalRoot 0 (start n true) := by
  have h := flipC n false 0 (by dsimp [width]; omega)
  simp only [Nat.add_zero,Bool.not_false] at h
  simp [node,canonicalRoot,fixCore n 0 (by decide),h]

/-- The actual near-end compiler ties the two ring arms through all
constitutional fields at every size, on both scaffolds and placements. -/
theorem tie (n : Nat) (once high : Bool) :
    constitution? (molecularGraph n once high) 0 (start n false) (start n true) = some .eq := by
  let m := molecularGraph n once high
  have key (side : Bool) : ∃ k, RingMonoalkeneReport.key? m 0 (start n side) = some k := by
    have ne : 0 ≠ start n side := by cases side <;> simp [start]; omega
    have mem : (start n side,1) ∈ inventory m 0 := (root_inventory n once high).mem_iff.mpr
      (by cases side <;> simp [targetBonds,ParsedBondKind.order])
    have pos := (threshold m 0 (start n side) 0 ne).mpr ⟨1,mem,by decide⟩
    obtain ⟨k,read,_⟩ := ligand_key n once high 0 (start n side) (bound ..) pos
    exact ⟨k,read⟩
  obtain ⟨a,ha⟩ := key false
  obtain ⟨b,hb⟩ := key true
  have compiled (i k) (read : RingMonoalkeneReport.key? m 0 (start n i) = some k) :
      m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation (m.atomCount+1) (canonicalRoot 0 (start n i)) = some k := by
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp read
    cases ok : v.complete <;> simp [ok,guard] at rest
    exact rest ▸ hv
  have right := compiled _ _ hb
  rw [← root_swap n] at right
  have equal := TetraStereo.Examples.CumuleneRingFamily.KeyExchange.tie_of_exchange m representedRule1bObservation
    (node n) (children n once high) (terminal n once high) (localKey n once high) _ _ _ _ (compiled _ _ ha) right
  change constitution? m _ _ _ = _
  simp [constitution?,ha,hb,equal]

end PartnerConstitutionalTie
assert_kernel_only PartnerConstitutionalTie.children
assert_kernel_only PartnerConstitutionalTie.tie
