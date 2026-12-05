import CyclicOximeCircuitPriority
import PartnerConstitutionalTie

namespace RingLigandExchange
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine PartnerDonorBranches
open TetraStereo.UniversalProof.NativePhysicalChildTransport
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private copies seeds_from_inventory threshold from PartnerDonorBranches
open private mapCopy_injective childOfCopy_transport from TetraStereo.UniversalProof.NextFrontier.NativePhysicalChildTransport
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut

/-- Orientation-independent incidence with multiplicity and written bond orders.
Atom records include element and isotope. Written neighbour order is immaterial. -/
structure Exchange (m : RawMolecule) (σ : Nat ≃ Nat) : Prop where
  atoms : ∀ a, m.atomAt? (σ a) = m.atomAt? a
  bonds : ∀ a, ((inventory m a).map (mapCopy σ)).Perm (inventory m (σ a))

private theorem bond {m σ} (ex : Exchange m σ) (v w : Nat) : m.bondOrder (σ v) (σ w) = m.bondOrder v w := by
  by_cases eq : v = w
  · subst w; simp [bondOrder]
  have ne := σ.injective.ne eq
  have mem (k : Nat) : (σ w,k) ∈ inventory m (σ v) ↔ (w,k) ∈ inventory m v := by
    rw [← (ex.bonds v).mem_iff]
    simp [mapCopy,σ.injective.eq_iff,List.mem_map]
  have limits (k : Nat) := (threshold m _ _ k ne).trans ((by simp only [mem] :
    (∃ j, (σ w,j) ∈ inventory m (σ v) ∧ k < j) ↔ _).trans (threshold m _ _ k eq).symm)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => (Nat.lt_irrefl _) ((limits _).mp lt))
    (Nat.le_of_not_gt fun lt => (Nat.lt_irrefl _) ((limits _).mpr lt))

private theorem order {m σ} (ex : Exchange m σ) (p : CanonicalBranchNode) (a : Nat) :
    m.canonicalBondOrder (mapNode σ p) (σ a) = m.canonicalBondOrder p a := by
  have ox (x y) : m.isTrigonalPyramidalOxidoRootEdge (σ x) (σ y) = m.isTrigonalPyramidalOxidoRootEdge x y := by
    simp [isTrigonalPyramidalOxidoRootEdge,ex.atoms,bond ex]
  cases hist : p.history with
  | nil => simp [canonicalBondOrder,mapNode,hist,bond ex]
  | cons x xs =>
    cases xs with
    | nil => simp [canonicalBondOrder,mapNode,hist,bond ex]
    | cons y ys =>
      have eq : (σ a == σ y) = (a == y) := by by_cases h : a = y <;> simp [h,σ.injective.eq_iff]
      cases ys with
      | nil => simp only [canonicalBondOrder,mapNode,hist,List.map_cons,List.map_nil,eq,ox y x,bond ex]
      | cons => simp [canonicalBondOrder,mapNode,hist,bond ex]

theorem children {m σ} (ex : Exchange m σ) (p : CanonicalBranchNode) :
    ((m.canonicalChildren p).map (mapNode σ)).Perm (m.canonicalChildren (mapNode σ p)) := by
  have seeds (e : Entry) : (copies m p e).map (mapCopy σ) = copies m (mapNode σ p) (mapCopy σ e) := by
    simp [copies,mapCopy,List.map_map,Function.comp_def,order ex]
  have perm := (ex.bonds p.atom).flatMap_right (copies m (mapNode σ p))
  simp only [List.flatMap_map,← seeds,← List.map_flatMap] at perm
  have rem := perm.erase (mapCopy σ (p.parent,0))
  rw [← List.map_erase (mapCopy_injective σ)] at rem
  have lift (e : Entry) : mapNode σ (child p e) = child (mapNode σ p) (mapCopy σ e) :=
    (childOfCopy_transport σ p e).symm
  cases flag : p.forcedLeaf with
  | true => simp [canonicalChildren,show (mapNode σ p).forcedLeaf = p.forcedLeaf from rfl,flag]
  | false =>
    rw [expand m p flag,expand m _ (show (mapNode σ p).forcedLeaf = false from flag),seeds_from_inventory,seeds_from_inventory]
    simpa only [List.map_map,Function.comp_def,lift] using rem.map (child (mapNode σ p))

private theorem nodeKey {m σ} (ex : Exchange m σ) (iso : m.localizedMancudeEdges = []) (p : CanonicalBranchNode)
    (l u : Bool) (a b : CanonicalBranchKey)
    (left : m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation p l = some a)
    (right : m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (mapNode σ p) u = some b) :
    mapCanonicalAtomicLayers a.rule1a = mapCanonicalAtomicLayers b.rule1a ∧ a.rule1b = b.rule1b ∧ a.rule2 = b.rule2 := by
  have label : m.canonicalRule1aLabelAuthoritative? (mapNode σ p) = m.canonicalRule1aLabelAuthoritative? p := by
    cases h : p.provenance <;> simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,iso,
      containsUndirectedEdge,mapNode,h,atomZAt,ex.atoms]
  have dist : representedRule1bObservation (mapNode σ p) = representedRule1bObservation p := by
    cases h : p.provenance <;> simp [representedRule1bObservation,mapNode,CanonicalBranchNode.depth,
      Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,← List.map_reverse,firstNatIndex_map,h]
  unfold canonicalRootKeyAuthoritativeWithRule1b? at left right
  rw [label,dist] at right
  obtain ⟨_,hz,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨_,hd,ok⟩ := Option.bind_eq_some_iff.mp rest
  cases ok
  simp only [hz,hd,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at right
  subst b
  simp [mapNode,atomMassAt,atomMassAt?,ex.atoms]

theorem compiled {m σ} (ex : Exchange m σ) (iso : m.localizedMancudeEdges = []) (p a : Nat)
    {x y} (left : RingMonoalkeneReport.key? m p a = some x)
    (right : RingMonoalkeneReport.key? m (σ p) (σ a) = some y) :
    compareCanonicalBranchKeys x y = .eq := by
  have read {p a k} (ok : RingMonoalkeneReport.key? m p a = some k) :
      m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation (m.atomCount+1) (canonicalRoot p a) = some k := by
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases h : v.complete <;> simp [h,guard] at rest
    exact rest ▸ hv
  have terminal (n : CanonicalBranchNode) : m.canonicalTerminal n = m.canonicalTerminal (mapNode σ n) := by
    have l := (children ex n).length_eq
    rw [List.length_map] at l
    have emp (xs : List CanonicalBranchNode) : xs.isEmpty = (xs.length == 0) := by cases xs <;> rfl
    simp [canonicalTerminal,show (mapNode σ n).forcedLeaf = n.forcedLeaf from rfl,emp,l]
  exact TetraStereo.Examples.CumuleneRingFamily.KeyExchange.tie_of_exchange m representedRule1bObservation
    (mapNode σ) (children ex) terminal (nodeKey ex iso) _ _ _ _ (read left) (read right)

end RingLigandExchange
assert_kernel_only RingLigandExchange.compiled
