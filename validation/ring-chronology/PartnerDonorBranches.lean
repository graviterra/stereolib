import PartnerHydrogenLeaves
import Mathlib.Data.List.Perm.Subperm

/-! Recover the full local occurrence expansion from distinct physically
witnessed neighbours that exhaust the written incident bond-order sum. -/
namespace PartnerDonorBranches
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology PartnerHydrogenInventory PartnerDepth.Molecules
open private child expand realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut

abbrev Entry := Nat × Nat

private def atSite (v : Nat) (e : RawBond) : Option Entry :=
  if e.source == v then some (e.target,e.kind.order)
  else if e.target == v then some (e.source,e.kind.order) else none

def inventory (m : RawMolecule) (v : Nat) := m.bonds.filterMap (atSite v)

private theorem local_sum (es : List RawBond) (v : Nat) :
    ((es.filterMap (atSite v)).map Prod.snd).sum = (es.map (incidentContributionAt v)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases l : e.source = v <;> by_cases r : e.target = v <;>
      simp [atSite,incidentContributionAt,l,r,ih]

private theorem weight_pos {m : RawMolecule} {v : Nat} {e : Entry} (he : e ∈ inventory m v) : 0 < e.2 := by
  obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp he
  have pos : 0 < b.kind.order := by cases b.kind <;> decide
  by_cases l : b.source = v <;> by_cases r : b.target = v <;>
    simp [atSite,l,r] at hb <;> subst e <;> exact pos

/-- Positive bond orders make a saturated list of distinct witnessed
entries the entire local multiset, even if other sites have malformed or
repeated records. The argument works for mixed bond orders. -/
theorem exhaust (m : RawMolecule) (v : Nat) (xs : List Entry)
    (distinct : xs.Nodup) (present : xs ⊆ inventory m v)
    (full : (xs.map Prod.snd).sum = m.incidentBondOrderSum v) :
    (inventory m v).Perm xs := by
  obtain ⟨ys,perm,sub⟩ := List.subperm_iff.mp (distinct.subperm present)
  obtain ⟨extra,all⟩ := sub.exists_perm_append
  have eqv := perm.symm.trans all
  have sum := (eqv.map Prod.snd).sum_eq
  simp only [List.map_append,List.sum_append] at sum
  have size : ((inventory m v).map Prod.snd).sum = m.incidentBondOrderSum v :=
    (local_sum m.bonds v).trans (incidentBondOrderSum_eq_incidentContributionAt_sum m v).symm
  cases extra with
  | nil => simpa using eqv
  | cons e tail =>
    have pos := weight_pos (eqv.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self))
    simp only [List.map_cons,List.sum_cons] at sum
    omega

private theorem local_link {m : RawMolecule} {v a : Nat} {b : RawBond} (inMol : b ∈ m.bonds)
    (ends : b.connects v a = true) : (a,b.kind.order) ∈ inventory m v := by
  apply List.mem_filterMap.mpr
  refine ⟨b,inMol,?_⟩
  simp only [RawBond.connects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ends
  rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp_all [atSite]

private theorem directed_gt (a b t : Nat) (es : List RawBond) (init : Nat) :
    t < es.foldl (fun acc e => if e.directedConnects a b then max acc e.kind.order else acc) init ↔
    t < init ∨ ∃ e ∈ es, e.directedConnects a b = true ∧ t < e.kind.order := by
  induction es generalizing init with
  | nil => simp
  | cons e es ih =>
    by_cases link : e.directedConnects a b = true <;>
      simp [List.foldl_cons,ih,link]
    tauto

private theorem threshold (m : RawMolecule) (v a t : Nat) (ne : v ≠ a) :
    t < m.bondOrder v a ↔ ∃ k, (a,k) ∈ inventory m v ∧ t < k := by
  simp only [bondOrder,ne,if_false,lt_max_iff,directedBondOrder,directed_gt,Nat.not_lt_zero,false_or]
  constructor
  · rintro (⟨b,h,link,w⟩|⟨b,h,link,w⟩)
    · exact ⟨_,local_link h (by simp only [RawBond.connects,Bool.or_eq_true]; exact Or.inl link),w⟩
    · exact ⟨_,local_link h (by simp only [RawBond.connects,Bool.or_eq_true]; exact Or.inr link),w⟩
  · rintro ⟨k,mem,gt⟩
    obtain ⟨e,he,look⟩ := List.mem_filterMap.mp mem
    unfold atSite at look
    split at look
    next l =>
      have eq := Option.some.inj look
      exact .inl ⟨e,he,by simp_all [RawBond.directedConnects,Prod.ext_iff],(show e.kind.order = k from congrArg Prod.snd eq) ▸ gt⟩
    next =>
      split at look
      next r =>
        have eq := Option.some.inj look
        exact .inr ⟨e,he,by simp_all [RawBond.directedConnects,Prod.ext_iff],(show e.kind.order = k from congrArg Prod.snd eq) ▸ gt⟩
      next => contradiction

/-- A locally unique written multiplicity gives the production matrix
order without requiring global record uniqueness or graph admission. -/
theorem local_order (m : RawMolecule) (v a k : Nat) (ne : v ≠ a)
    (mem : (a,k) ∈ inventory m v) (unique : ∀ w, (a,w) ∈ inventory m v → w=k) :
    m.bondOrder v a = k := by
  have upper : ¬ k < m.bondOrder v a := by
    rw [threshold m v a k ne]
    rintro ⟨w,hw,gt⟩
    exact (Nat.ne_of_gt gt) (unique _ hw)
  apply Nat.le_antisymm (Nat.le_of_not_gt upper)
  exact Nat.le_of_not_gt fun smaller => (Nat.lt_irrefl _) ((threshold m v a _ ne).mpr ⟨_,mem,smaller⟩)

private def copies (m : RawMolecule) (p : CanonicalBranchNode) (e : Entry) :=
  (List.range (m.canonicalBondOrder p e.1)).map fun i => (e.1,i)

private theorem seeds_from_inventory (m : RawMolecule) (p : CanonicalBranchNode) :
    m.canonicalChildCopies p = ((inventory m p.atom).flatMap (copies m p)).erase (p.parent,0) := by
  unfold canonicalChildCopies
  rw [eraseCanonicalParentCopy_eq_erase]
  congr 1
  unfold inventory
  generalize m.bonds = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.filterMap_cons]
    rw [ih]
    by_cases l : e.source = p.atom <;> by_cases r : e.target = p.atom <;>
      simp [atSite,copies,l,r]

/-- Expand one locally certified neighbourhood. Erase only copy zero of
the entering edge. The production child constructor supplies the physical
history and the correct revisit or multiple-bond provenance. -/
theorem children_from_inventory (m : RawMolecule) (p : CanonicalBranchNode) (xs : List Entry)
    (live : p.forcedLeaf = false) (complete : (inventory m p.atom).Perm xs) :
    (m.canonicalChildren p).Perm
      (((xs.flatMap (copies m p)).erase (p.parent,0)).map (child p)) := by
  rw [expand m p live,seeds_from_inventory]
  exact (((complete.flatMap_right _).erase _).map _)

open private used_formula coreDegree Block.counts from PartnerHydrogenInventory
open private arm_edges bound from PartnerRingTopology
open private canonical_single from PartnerHydrogenLeaves

def incoming (n : Nat) (right : Bool) := start n right + (n+3)
def tether (n : Nat) := 5+2*(n+4)
def donorSites (n : Nat) (right : Bool) :=
  [incoming n right,incoming n (!right),tether n,8*n+35]

private def singles (sites : List Nat) : List Entry := sites.map (fun a => (a,1))

private theorem singles_iff (sites : List Nat) (a k : Nat) :
    (a,k) ∈ singles sites ↔ a ∈ sites ∧ k=1 := by
  simp [singles,eq_comm]

private theorem total_after_expansion (m : RawMolecule) (v : Nat) (bound : v < m.atomCount) :
    m.withExplicitHydrogens.incidentBondOrderSum v = m.incidentBondOrderSum v+m.hydrogenCountAt v := by
  rw [← completeHydrogenExpansion_incidentBondOrderSum m v bound]
  simp only [incidentBondOrderSum,withExplicitHydrogens_bonds_eq_fold]

private theorem donor_counts (n : Nat) (once high : Bool) :
    (skeleton n once high).hydrogenCountAt 2 = 1 ∧ (counts n once high).getD 2 0 = 1 ∧
      ((counts n once high).take 2).sum = 0 := by
  have read := congrArg (fun xs : List Nat => xs[2]?) (all_counts n once high)
  have bound : 2 < (skeleton n once high).atomCount := by rw [(heavy_counts ..).1]; omega
  simp [bound,blocks,Block.counts,List.replicate_succ] at read
  exact ⟨read,by simp [counts,blocks,Block.counts,List.replicate_succ],
    by simp [counts,blocks,Block.counts,List.replicate_succ]⟩

/-- The raw donor carries precisely four physical single bonds for every
length. Reversing the selected ring arm exchanges the first two entries. -/
theorem donor_inventory (n : Nat) (once high right : Bool) :
    (inventory (molecularGraph n once high) 2).Perm (singles (donorSites n right)) := by
  let m := skeleton n once high
  let l := n+4
  have inside : 2 < m.atomCount := by rw [show m.atomCount = _ from (heavy_counts ..).1]; omega
  have heavy (a : Nat) (atFork : a=4+l ∨ a=4+2*l ∨ a=5+2*l) :
      (a,1) ∈ inventory (molecularGraph n once high) 2 := by
    have ha : a < m.atomCount := by
      rw [show m.atomCount = _ from (heavy_counts n once high).1]; dsimp [l] at atFork; omega
    have raw := ((fork_inventory n once high a .single).2.2.1).mpr ⟨atFork,rfl⟩
    have old := (expanded_heavy_joined m 2 a .single inside ha).mpr raw
    rcases old with hit|hit
    · exact local_link hit (by simp [RawBond.connects])
    · exact local_link hit (by simp [RawBond.connects])
  obtain ⟨one,num,pre⟩ := donor_counts n once high
  have hInc := PartnerHydrogenLeaves.incident n once high 2 0 (by omega) (by omega)
  rw [pre] at hInc
  simp only [Nat.add_zero] at hInc
  have hydrogen : (8*n+35,1) ∈ inventory (molecularGraph n once high) 2 := by
    have he : (⟨2,8*n+35,.single⟩ : RawBond) ∈ (molecularGraph n once high).bonds := by
      apply List.mem_of_mem_filter
      rw [hInc]; simp
    exact local_link he (by simp [RawBond.connects])
  apply exhaust
  · cases right <;> simp [singles,donorSites,incoming,start,tether] <;> omega
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    cases right <;> simp [donorSites,incoming,start,tether] at ha <;>
      first | exact hydrogen | (rcases ha with h|h|h|h <;> subst a <;>
        first | exact hydrogen | (apply heavy; dsimp [l]; omega))
  · have before : m.incidentBondOrderSum 2 = 3 := by
      rw [used_formula]; simp [writtenValence,coreDegree]
    change _ = m.withExplicitHydrogens.incidentBondOrderSum 2
    rw [total_after_expansion _ _ inside,before,one]
    simp [singles,donorSites]

private theorem single_copies (m : RawMolecule) (p : CanonicalBranchNode) (xs : List Nat)
    (orders : ∀ a ∈ xs, m.canonicalBondOrder p a = 1) :
    (singles xs).flatMap (copies m p) = xs.map (fun a => (a,0)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have rest := ih (fun b hb => orders b (List.mem_cons_of_mem _ hb))
    change copies m p (a,1) ++ (singles xs).flatMap (copies m p) = _
    rw [rest]
    simp [copies,orders a (by simp)]

/-- All-single local environments compile to the real outward occurrences
when the remaining neighbours are fresh in the entering history. -/
theorem fresh_children (m : RawMolecule) (p : CanonicalBranchNode) (rest : List Nat)
    (live : p.forcedLeaf = false) (noSelf : p.atom ∉ p.parent::rest)
    (physical : (inventory m p.atom).Perm (singles (p.parent::rest)))
    (outward : ∀ a ∈ rest, a ∉ p.history) :
    (m.canonicalChildren p).Perm (rest.map (realStep p)) := by
  have orders (a : Nat) (ha : a ∈ p.parent::rest) : m.canonicalBondOrder p a = 1 := by
    apply canonical_single
    apply local_order m p.atom a 1 (fun eq => noSelf (eq.symm ▸ ha))
    · exact physical.mem_iff.mpr ((singles_iff ..).mpr ⟨ha,rfl⟩)
    · intro w hw
      exact ((singles_iff ..).mp (physical.mem_iff.mp hw)).2
  have comp := children_from_inventory m p _ live physical
  rw [single_copies _ _ _ orders] at comp
  simp only [List.map_cons,List.erase_cons_head,List.map_map] at comp
  apply comp.trans
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro a ha
  simp [child,realStep,outward _ ha]

/-- The actual arrival at the donor, with physical parent determined by
the chosen arm as well as the complete history. -/
private theorem arrival (n : Nat) (once high right : Bool) :
    let path := arm n right
    let d : CanonicalBranchNode := ⟨2,incoming n right,2 :: path.reverse ++ [0],.realAtom⟩
    RingChemicalPriority.occurrence? (molecularGraph n once high) (0 :: path ++ [2]) = some d := by
  have simple : (0 :: arm n right ++ [2]).Nodup := by
    cases right <;> simp [arm,start,List.nodup_append,List.nodup_range'] <;> grind
  have run := RawRingClosure.real_itinerary (molecularGraph n once high) 0 _ (bound ..) simple
    (arm_edges n once high right)
  let runPrefix := List.range' (start n right) (n+3)
  have splitArm : arm n right = runPrefix ++ [incoming n right] := List.range'_1_concat
  simpa [splitArm,List.foldl_append,realStep,fold_history,canonicalCenterRoot,List.append_assoc] using run

/-- After entering donor 2 along either arm of the written ring, its
three outward real branches are the other arm, the tether, and hydrogen.
All identities, parent pointers, histories and multiplicities are fixed. -/
theorem donor_children (n : Nat) (once high right : Bool) :
    let path := arm n right
    let d : CanonicalBranchNode := ⟨2,incoming n right,2 :: path.reverse ++ [0],.realAtom⟩
    let m := molecularGraph n once high
    RingChemicalPriority.occurrence? m (0 :: path ++ [2]) = some d ∧
      (m.canonicalChildren d).Perm
        ([incoming n (!right),tether n,8*n+35].map (realStep d)) := by
  refine ⟨arrival ..,fresh_children _ _ _ rfl ?_ (donor_inventory ..) ?_⟩
  · cases right <;> simp [incoming,start,tether] <;> omega
  · intro a ha
    cases right <;> simp [arm,start,tether,incoming,List.mem_range'_1] at ha ⊢ <;> omega

end PartnerDonorBranches
assert_kernel_only PartnerDonorBranches.exhaust
assert_kernel_only PartnerDonorBranches.local_order
assert_kernel_only PartnerDonorBranches.children_from_inventory
assert_kernel_only PartnerDonorBranches.donor_inventory
assert_kernel_only PartnerDonorBranches.donor_children
