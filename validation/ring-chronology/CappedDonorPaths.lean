import CappedDicationTree
import PartnerProjectedPaths

/-! The three heavy-atom rays at the donor of every opened dication. -/
namespace CappedDonorPaths
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerRingTopology
open PartnerDepth.Molecules CappedBondInventory CappedDicationGraph RawRingClosure
open private single keep from CappedBondInventory
open private records cap_reach from CappedDicationGraph
open private realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut
open private source from TetraStereo.Engine.RingAlkeneAuxiliary
open private lift_walk model_valid mark Valid from PartnerProjectedPaths
open private tree_root followed from TetraStereo.Engine.RingRawForkExchange
open private direct from TetraStereo.Engine.RingOccurrenceTreeAgreement
open private advance from TetraStereo.Engine.RingEndocyclicClosure

/-- Every simple physical path lifts to the actual unsorted occurrence tree
rooted at its first atom, with exactly its original physical history. -/
theorem in_tree {m : RawMolecule} (ad : m.Admissible) {root : Nat} (inside : root < m.atomCount)
    (xs : List Nat) (simple : (root :: xs).Nodup) (edges : (root :: xs).IsChain (Linked m)) :
    ∃ t c, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some t ∧
      RingTwoSidedDonors.follow? xs ⟨t,none⟩ = some c ∧
      source c.tree = xs.foldl realStep (canonicalCenterRoot root) ∧
      RingCoreCopies.occurrenceTree? m (m.atomCount+2-xs.length)
        (xs.foldl realStep (canonicalCenterRoot root)) = some c.tree := by
  obtain ⟨t,built⟩ := RingRawForkExchange.root_tree_total (m := m)
    (fun e he => ⟨(ad.1 e he).1,(ad.1 e he).2.1⟩) inside
  have v : Valid m t := by
    change (RingOccurrenceTreeAgreement.evaluate (mark m) t).2
    rw [direct _ _ _ _ _ built]
    exact model_valid ad.1 inside _ .root (by simp [canonicalCenterRoot]; omega)
  have raw := real_itinerary m root xs inside simple edges
  obtain ⟨c,walk,eq,_,_⟩ := lift_walk ad xs (c := ⟨t,none⟩) (.original v) (tree_root built)
    (.root (center := root)) rfl (by simpa [RingChemicalPriority.occurrence?,inside,advance] using raw)
  exact ⟨t,c,built,walk,eq,(followed xs _ _ _ _ built walk).2⟩

private theorem chain (m : RawMolecule) (p lo k q : Nat)
    (head : Linked m p lo) (steps : ∀ i < k, Linked m (lo+i) (lo+i+1))
    (last : Linked m (lo+k) q) : (p :: List.range' lo (k+1) ++ [q]).IsChain (Linked m) := by
  induction k generalizing p lo with
  | zero => exact List.isChain_cons_cons.mpr ⟨head,List.isChain_pair.mpr last⟩
  | succ k ih =>
    apply List.isChain_cons_cons.mpr
    refine ⟨head,ih lo (lo+1) (by simpa using steps 0 (by omega)) (fun i hi => ?_) ?_⟩
    · simpa only [show lo+1+i = lo+(i+1) by omega] using steps (i+1) (by omega)
    · simpa only [show lo+1+k = lo+(k+1) by omega] using last

private theorem reverse_chain {m p q xs} (h : (p :: xs ++ [q]).IsChain (Linked m)) :
    (q :: xs.reverse ++ [p]).IsChain (Linked m) := by
  simpa [List.reverse_append,List.append_assoc] using List.isChain_reverse.mpr (h.imp fun _ _ e => linked_comm e)

def cap (n : Nat) := 8*n+36

def capRun (n : Nat) (right : Bool) (j : Fin (n+3)) :=
  (List.range' (cutAtom n right j+1) (n+3-j.val)).reverse

def tether (n : Nat) := List.range' (5+2*(n+4)) (n+4)

/-- The cap on the donor side is the second appended carbon. The suffix
of the cut arm has exactly n+3-j methylenes from donor to cap. -/
theorem rays (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    (2 :: capRun n right j ++ [cap n]).IsChain (Linked m) ∧
    (2 :: (arm n right).reverse ++ [0]).IsChain (Linked m) ∧
    (2 :: tether n ++ [3]).IsChain (Linked m) := by
  let old := skeleton n true high
  let a := cutAtom n right j
  let c := core old a (a+1)
  intro m
  have upper (r) : 5 ≤ start n r ∧ start n r ≤ 5+(n+4) := by cases r <;> simp [start]
  have rangeA : 5 ≤ a ∧ a < 5+2*(n+4) := by dsimp [a,cutAtom]; have := upper (!right); omega
  have lift {x y} (h : Linked c x y) : Linked m x y := by
    obtain ⟨e,mem,test⟩ := h
    exact ⟨e,c.withExplicitHydrogens_oldBond_mem e mem,test⟩
  have stay {x y} (edge : single x y ∈ old.bonds) (off : x ≠ a ∨ y ≠ a+1) (rev : x ≠ a+1 ∨ y ≠ a) :
      Linked m x y := lift (cap_reach edge (by simp [keep]; grind))
  have mid (r) (i : Nat) (bound : i < n+3) (off : start n r+i ≠ a) :
      Linked m (start n r+i) (start n r+i+1) := stay
    (records n high r (Or.inr (Or.inl ⟨by omega,by omega,rfl⟩))) (.inl off) (by omega)
  have endArm (r) : Linked m (start n r+(n+3)) 2 :=
    stay (records n high r (Or.inr (Or.inr ⟨rfl,rfl⟩))) (.inr (by omega)) (.inr (by omega))
  constructor
  · apply reverse_chain
    let k := n+2-j.val
    have len : n+3-j.val = k+1 := by dsimp [k]; omega
    rw [len]
    apply chain
    · apply linked_comm
      have same : cap n = old.atomCount+1 := by rw [show old.atomCount = _ from (heavy_counts n true high).1]; simp [cap]
      rw [same]
      exact lift ⟨single (a+1) (old.atomCount+1),List.mem_append_right _ (by simp),by simp [RawBond.connects,a]⟩
    · intro i hi
      have h := mid (!right) (j.val+1+i) (by dsimp [k] at hi; omega) (by dsimp [a,cutAtom]; omega)
      simpa only [cutAtom,Nat.add_assoc] using h
    · have eq : cutAtom n right j+1+k = start n (!right)+(n+3) := by dsimp [cutAtom,k]; omega
      rw [eq]
      exact endArm _
  constructor
  · apply reverse_chain
    apply chain
    · exact stay (records n high right (Or.inl ⟨rfl,rfl⟩)) (.inl (by omega)) (.inl (by omega))
    · intro i hi
      apply mid right i hi
      cases right <;> simp [a,cutAtom,start] <;> omega
    · exact endArm _
  · let lo := 5+2*(n+4)
    let s : Segment := ⟨2,lo,n+3,some 3⟩
    have record {x y} (h : x = 2 ∧ y = lo ∨ lo ≤ x ∧ x < lo+(n+3) ∧ y = x+1 ∨ x = lo+(n+3) ∧ 3 = y) :
        single x y ∈ old.bonds := by
      rw [show old.bonds = _ from heavy_bonds n true high]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,by simp [s,segments,lo],
        (in_segment ..).mpr ⟨rfl,by simpa [s] using h⟩⟩)
    apply chain
    · exact stay (record (.inl ⟨rfl,rfl⟩)) (.inl (by omega)) (.inl (by omega))
    · intro i hi
      apply stay (record (.inr (.inl ⟨by dsimp [lo]; omega,by dsimp [lo]; omega,rfl⟩))) <;> dsimp [lo] <;> omega
    · exact stay (record (.inr (.inr ⟨rfl,rfl⟩))) (.inr (by omega)) (.inr (by omega))

/-- The concrete subtree read by the compiler, at the exact residual fuel,
with an explicit real endpoint and its full physical history. -/
def Reached (m : RawMolecule) (spacers : List Nat) (tip : Nat) : Prop :=
  let xs := spacers ++ [tip]
  ∃ t c, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
    RingTwoSidedDonors.follow? xs ⟨t,none⟩ = some c ∧
    (source c.tree).atom = tip ∧ (source c.tree).provenance = .realAtom ∧
    (source c.tree).history = tip :: spacers.reverse ++ [2] ∧
    RingCoreCopies.occurrenceTree? m (m.atomCount+2-xs.length) (source c.tree) = some c.tree

private theorem reached {m : RawMolecule} (ad : m.Admissible) (inside : 2 < m.atomCount)
    {sp tip} (simple : (2 :: sp ++ [tip]).Nodup) (edges : (2 :: sp ++ [tip]).IsChain (Linked m)) :
    Reached m sp tip := by
  obtain ⟨t,c,built,walk,eq,sub⟩ := in_tree ad inside _ simple edges
  refine ⟨t,c,built,walk,?_,?_,?_,eq.symm ▸ sub⟩
  all_goals simp [eq,List.foldl_append,realStep,fold_history,canonicalCenterRoot]

theorem three_rays (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    Reached m (capRun n right j) (cap n) ∧ Reached m (arm n right).reverse 0 ∧ Reached m (tether n) 3 ∧
      (capRun n right j).length = n+3-j.val ∧ (arm n right).length = n+4 ∧ (tether n).length = n+4 := by
  intro m
  obtain ⟨c,a,b⟩ := rays n high right j
  have ad := CappedDicationTree.opened_admitted n high right j
  have inside : 2 < m.atomCount := by dsimp [m]; rw [(sizes ..).1]; omega
  refine ⟨reached ad inside ?_ c,reached ad inside ?_ a,reached ad inside ?_ b,by simp [capRun],
    by simp [arm],by simp [tether]⟩
  · cases right <;> simp [capRun,cutAtom,start,cap,List.nodup_append,List.nodup_range',List.mem_range'_1] <;> grind
  · cases right <;> simp [arm,start,List.nodup_append,List.nodup_range',List.mem_range'_1] <;> grind
  · simp [tether,List.nodup_append,List.nodup_range',List.mem_range'_1]; grind

end CappedDonorPaths
assert_kernel_only CappedDonorPaths.in_tree
assert_kernel_only CappedDonorPaths.rays
assert_kernel_only CappedDonorPaths.three_rays
