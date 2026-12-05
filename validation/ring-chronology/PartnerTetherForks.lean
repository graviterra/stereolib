import PartnerDonorBranches

/-! Both comparison forks, reached through the tether from either ring arm.
The single/double switch changes forward and parent-edge duplicate copies. -/
namespace PartnerTetherForks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerDonorBranches PartnerRingTopology PartnerHydrogenInventory PartnerDepth.Molecules RawRingClosure
open private used_formula coreDegree Block.counts from PartnerHydrogenInventory
open private local_link copies total_after_expansion from PartnerDonorBranches
open private realStep fold_history child from TetraStereo.Engine.RingEndocyclicCoreCut
open private path_chain arm_edges bound from PartnerRingTopology
open private path from PartnerDepth

def span (n : Nat) := List.range' (tether n) (n+4)
def beforeFork (n : Nat) := 4+3*(n+4)
def side (n : Nat) := 5+3*(n+4)
def haloArm (n : Nat) := 7+4*(n+4)+2*n+6
def ether (n : Nat) := haloArm n+n+2

def remoteBond (once : Bool) : ParsedBondKind := if once then .single else .double

def typedFork (n : Nat) (once far : Bool) : List (Nat × ParsedBondKind) :=
  if far then [(3,remoteBond once),(haloArm n,.single),(ether n,.single)]
  else [(4,remoteBond once),(beforeFork n,.single),(side n,.single)]

def row (n : Nat) (once far : Bool) := (typedFork n once far).map fun (a,k) => (a,k.order)

private theorem fork_witness (n : Nat) (once high far : Bool) (a : Nat) (k : ParsedBondKind)
    (hit : (a,k) ∈ typedFork n once far) :
    (a,k.order) ∈ inventory (molecularGraph n once high) (if far then 4 else 3) := by
  let m := skeleton n once high
  have boundA : a < m.atomCount := by
    rw [show m.atomCount = _ from (heavy_counts n once high).1]
    cases far <;> simp [typedFork,beforeFork,side,haloArm,ether] at hit <;> omega
  have boundV : (if far then 4 else 3) < m.atomCount := by
    rw [show m.atomCount = _ from (heavy_counts n once high).1]; split <;> omega
  have edge : joined m (if far then 4 else 3) a k := by
    cases far with
    | false =>
      apply ((fork_inventory n once high a k).2.2.2.1).mpr
      simpa [typedFork,remoteBond,beforeFork,side,or_and_right] using hit
    | true =>
      apply ((fork_inventory n once high a k).2.2.2.2).mpr
      simpa [typedFork,remoteBond,haloArm,ether,or_and_right] using hit
  rcases (expanded_heavy_joined m _ a k boundV boundA).mpr edge with h|h
  · exact local_link h (by simp [RawBond.connects])
  · exact local_link h (by simp [RawBond.connects])

theorem fork_inventory_exact (n : Nat) (once high far : Bool) :
    (inventory (molecularGraph n once high) (if far then 4 else 3)).Perm (row n once far) := by
  let m := skeleton n once high
  let v : Nat := if far then 4 else 3
  have inside : v < m.atomCount := by
    rw [show m.atomCount = _ from (heavy_counts n once high).1]; dsimp [v]; split <;> omega
  have check := congrArg (fun xs : List Nat => xs[v]?) (all_counts n once high)
  have zero : m.hydrogenCountAt v = 0 := by
    cases far <;> simpa [m,v,blocks,Block.counts,List.replicate_succ,show 3 < m.atomCount by
      rw [show m.atomCount = _ from (heavy_counts n once high).1]; omega,show 4 < m.atomCount by
      rw [show m.atomCount = _ from (heavy_counts n once high).1]; omega] using check
  apply exhaust
  · cases far <;> simp [row,typedFork,beforeFork,side,haloArm,ether] <;> omega
  · intro e mem
    obtain ⟨⟨a,k⟩,hit,rfl⟩ := List.mem_map.mp mem
    exact fork_witness _ _ _ _ _ _ hit
  · change _ = m.withExplicitHydrogens.incidentBondOrderSum v
    rw [total_after_expansion _ _ inside,zero,used_formula]
    cases far <;> cases once <;> simp [row,typedFork,remoteBond,ParsedBondKind.order,writtenValence,coreDegree,v]

private def weighted (e : Entry) := (List.range e.2).map fun i => (e.1,i)

private theorem deep_order (m : RawMolecule) (p : CanonicalBranchNode) (a : Nat)
    (deep : 2 < p.history.length) : m.canonicalBondOrder p a = m.bondOrder p.atom a := by
  unfold canonicalBondOrder
  split
  next x y eq => simp [eq] at deep
  next => rfl

private theorem copies_agree (m : RawMolecule) (p : CanonicalBranchNode) (xs : List Entry)
    (ok : ∀ e ∈ xs, m.canonicalBondOrder p e.1 = e.2) :
    xs.flatMap (copies m p) = xs.flatMap weighted := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons]
    rw [ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
    simp [copies,weighted,ok e (by simp)]

private theorem exact_seeds (n : Nat) (once high far : Bool) (p : CanonicalBranchNode)
    (atFork : p.atom = if far then 4 else 3) (live : p.forcedLeaf = false)
    (deep : 2 < p.history.length) :
    ((molecularGraph n once high).canonicalChildren p).Perm
      ((((row n once far).flatMap weighted).erase (p.parent,0)).map (child p)) := by
  let m := molecularGraph n once high
  have inv : (inventory m p.atom).Perm (row n once far) := atFork ▸ fork_inventory_exact ..
  have raw := children_from_inventory m p _ live inv
  have ok : ∀ e ∈ row n once far, m.canonicalBondOrder p e.1 = e.2 := by
    rintro ⟨a,k⟩ he
    rw [deep_order m p _ deep]
    refine local_order m p.atom a k ?_ (inv.mem_iff.mpr he) ?_
    · rw [atFork]
      cases far <;> simp [row,typedFork,haloArm,ether,beforeFork,side] at he ⊢ <;> omega
    · intro w hw
      have hw' := inv.mem_iff.mp hw
      cases far <;> cases once <;> simp [row,typedFork,haloArm,ether,beforeFork,side,remoteBond,ParsedBondKind.order] at he hw' <;> grind
  rwa [copies_agree _ _ _ ok] at raw

def itinerary (n : Nat) (right : Bool) := arm n right ++ [2] ++ span n ++ [3]

private theorem to_fork (n : Nat) (once high right : Bool) :
    (0 :: itinerary n right ++ [4]).IsChain (Linked (molecularGraph n once high)) := by
  let m := molecularGraph n once high
  have armPart := arm_edges n once high right
  have tetherPart : (2 :: span n ++ [3]).IsChain (Linked m) := by
    apply path_chain
    intro e he
    apply (skeleton n once high).withExplicitHydrogens_oldBond_mem
    simp only [skeleton,List.singleton_append,List.mem_append]
    simp only [span,tether] at he
    tauto
  have middle := (List.isChain_cons_split (R := Linked m) (a := 0) (l₁ := arm n right) (c := 2)
    (l₂ := span n ++ [3])).mpr ⟨armPart,by simpa only [List.cons_append] using tetherPart⟩
  have last : Linked m 3 4 := by
    refine ⟨⟨3,4,remoteBond once⟩,(skeleton n once high).withExplicitHydrogens_oldBond_mem _ ?_,by simp [RawBond.connects]⟩
    simp [skeleton,remoteBond]
  have done := (List.isChain_cons_split (R := Linked m) (a := 0) (l₁ := arm n right ++ [2] ++ span n)
    (c := 3) (l₂ := [4])).mpr ⟨by simpa [List.append_assoc] using middle,List.isChain_pair.mpr last⟩
  simpa [itinerary,List.append_assoc] using done

private theorem unique_path (n : Nat) (right : Bool) : (0 :: itinerary n right ++ [4]).Nodup := by
  cases right <;> simp [itinerary,span,arm,tether,start,List.nodup_append,List.nodup_range',List.mem_range'_1] <;> grind

def nearNode (n : Nat) (right : Bool) : CanonicalBranchNode :=
  ⟨3,beforeFork n,(0 :: itinerary n right).reverse,.realAtom⟩
def farNode (n : Nat) (right : Bool) : CanonicalBranchNode :=
  ⟨4,3,4 :: (nearNode n right).history,.realAtom⟩

theorem both_arrivals (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    RingChemicalPriority.occurrence? m (0 :: itinerary n right) = some (nearNode n right) ∧
      RingChemicalPriority.occurrence? m (0 :: itinerary n right ++ [4]) = some (farNode n right) := by
  let m := molecularGraph n once high
  have last := to_fork n once high right
  have nd := unique_path n right
  have nb : (0 :: itinerary n right).Nodup := List.nodup_append.mp nd |>.1
  have chain : (0 :: itinerary n right).IsChain (Linked m) :=
    last.left_of_append
  have nearRun := real_itinerary m 0 _ (bound ..) nb chain
  have farRun := real_itinerary m 0 _ (bound ..) nd last
  have sp : span n = List.range' (tether n) (n+3) ++ [beforeFork n] := by
    rw [span,List.range'_1_concat]
    congr 2
    dsimp [beforeFork,tether]; omega
  constructor
  · simpa [nearNode,itinerary,sp,List.foldl_append,realStep,fold_history,canonicalCenterRoot,List.append_assoc] using nearRun
  · simpa [farNode,nearNode,itinerary,List.foldl_append,realStep,fold_history,canonicalCenterRoot,List.append_assoc] using farRun

private def duplicate (p : CanonicalBranchNode) (a : Nat) : CanonicalBranchNode :=
  ⟨a,p.atom,a :: p.history,.multipleBondDuplicate p.depth⟩

/-- Unsorted physical children before the donor reader sorts their keys.
The near forward edge contributes a real carbon and, for a double bond,
a terminal copy of it. At the far end the parent-edge copy is retained
after removal of the real parent. -/
def forkChildren (n : Nat) (once right far : Bool) : List CanonicalBranchNode :=
  let p := if far then farNode n right else nearNode n right
  if far then
    (if once then [] else [duplicate p 3]) ++ [realStep p (haloArm n),realStep p (ether n)]
  else
    [realStep p 4] ++ (if once then [] else [duplicate p 4]) ++ [realStep p (side n)]

private theorem fresh_branches (n : Nat) (right : Bool) :
    4 ∉ (nearNode n right).history ∧ side n ∉ (nearNode n right).history ∧
    haloArm n ∉ (farNode n right).history ∧ ether n ∉ (farNode n right).history := by
  cases right <;>
    simp [farNode,nearNode,itinerary,span,arm,start,side,tether,haloArm,ether,List.mem_range'_1] <;> omega

theorem fork_children (n : Nat) (once high right far : Bool) :
    let p := if far then farNode n right else nearNode n right
    ((molecularGraph n once high).canonicalChildren p).Perm (forkChildren n once right far) := by
  let p := if far then farNode n right else nearNode n right
  have id : p.atom = if far then 4 else 3 := by cases far <;> rfl
  have live : p.forcedLeaf = false := by cases far <;> rfl
  have deep : 2 < p.history.length := by
    cases far <;> simp [p,nearNode,farNode,itinerary,arm,span]
    omega
  have expanded := exact_seeds n once high far p id live deep
  obtain ⟨newFour,newSide,newC,newO⟩ := fresh_branches n right
  have back : 4 ≠ beforeFork n := by dsimp [beforeFork]; omega
  have nearParent : (nearNode n right).parent = beforeFork n := rfl
  have farParent : (farNode n right).parent = 3 := rfl
  have fresh (v : CanonicalBranchNode) (a : Nat) (absent : a ∉ v.history) :
      child v (a,0) = realStep v a := by simp [child,realStep,absent]
  have copy (v : CanonicalBranchNode) (a : Nat) : child v (a,1) = duplicate v a := rfl
  cases far <;> cases once <;>
    simpa [p,forkChildren,row,typedFork,remoteBond,weighted,ParsedBondKind.order,
      show List.range 2 = [0,1] from rfl,nearParent,farParent,List.erase_cons,back,
      fresh _ _ newFour,fresh _ _ newSide,fresh _ _ newC,fresh _ _ newO,copy] using expanded

/-- Both multiple-bond occurrences are terminal for every length. -/
theorem duplicates_end (n : Nat) (once high right : Bool) :
    (molecularGraph n once high).canonicalChildren (duplicate (nearNode n right) 4) = [] ∧
    (molecularGraph n once high).canonicalChildren (duplicate (farNode n right) 3) = [] :=
  ⟨rfl,rfl⟩

end PartnerTetherForks
assert_kernel_only PartnerTetherForks.fork_inventory_exact
assert_kernel_only PartnerTetherForks.both_arrivals
assert_kernel_only PartnerTetherForks.fork_children
assert_kernel_only PartnerTetherForks.duplicates_end
