import AlkylGraphPath

/-! Realize the entire nuclear-charge profile of a saturated cycle ray,
including the actual terminal ring duplicate of the donor. -/
namespace SaturatedRingRay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RawRingClosure
open AlkylGraphPath ExpandedMethylene MethyleneOpening OpeningPriorityCertificate
open RingRationalLigand PartnerCorridorOrders
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private position_at_tip carbonZ from AlkylGraphPath
open private next? carbon extend_add from MethyleneOpening

/-- The simple cycle is root, middle, penultimate, last, root. Every
non-root atom is an ordinary methylene. Other cycles may meet the root. -/
structure Cycle (m : RawMolecule) (root : Nat) where
  middle : List Nat
  penultimate : Nat
  last : Nat
  simple : (root :: middle ++ [penultimate,last]).Nodup
  edges : (root :: middle ++ [penultimate,last]).IsChain (Linked m)
  closes : Linked m last root
  rootCarbon : m.atomAt? root = some (.aliphatic .C)
  carbons : ∀ i ∈ middle ++ [penultimate,last], m.atomAt? i = some (.aliphatic .C)
  saturated : ∀ i ∈ middle ++ [penultimate,last], m.incidentBondOrderSum i = 2

def Cycle.size {m root} (cycle : Cycle m root) := cycle.middle.length+3

private theorem leaf_rows {m : RawMolecule} {u : CanonicalSourceTree} (empty : children u = [])
    (z : m.atomZAt (source u).atom = 6) (f : Nat) : nuclear m f (forwardTree u) = carbon := by
  obtain ⟨q,cs⟩ := u
  change cs.toList = [] at empty
  change m.atomZAt q.atom = 6 at z
  cases f <;> simp only [forwardTree,forward_children,empty,List.map_nil,nuclear,z] <;> rfl

/-- Compute all addressed Rule 1a spheres of the actual ring branch
without assuming a branch tree or a copy count. -/
theorem rows {m : RawMolecule} {root} (ad : m.Admissible) (c : Cycle m root) :
    ∃ t u, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧ (source u).atom = c.middle.headD c.penultimate ∧
      ∀ d, nuclear m.withExplicitHydrogens d (forwardTree u) =
        (extend (c.size-1) carbon).take (d+1) := by
  obtain ⟨xs,s,q,simple,edges,close,rootC,carbons,saturated⟩ := c
  let out := m.withExplicitHydrogens
  let sp := xs ++ [s]
  have pathEq : sp ++ [q] = xs ++ [s,q] := by simp [sp,List.append_assoc]
  have rootIn := listGet?_eq_some_implies_lt _ _ _ rootC
  change root < m.atomCount at rootIn
  have rootEx : root < out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  have lift {a b} (h : Linked m a b) : Linked out a b := by
    obtain ⟨e,mem,connection⟩ := h
    exact ⟨e,m.withExplicitHydrogens_oldBond_mem _ mem,connection⟩
  have lifted := edges.imp (fun _ _ e => lift e)
  have good (a) (h : a ∈ xs ++ [s,q]) : Spacer m a := by
    refine ⟨listGet?_eq_some_implies_lt _ _ _ (carbons a h),?_,saturated a h,carbonZ (carbons a h)⟩
    simp only [hydrogenCountAt,carbons a h,saturated a h]
    rfl
  have endGood := good q (by simp)
  obtain ⟨t,dst,built,walk,src,_⟩ := CappedDonorPaths.in_tree (PartnerRootTotal.expansion_admissible m ad)
    rootEx _ simple lifted
  let far : CanonicalBranchNode := ⟨q,s,q::s::xs.reverse ++ [root],.realAtom⟩
  let copy : CanonicalBranchNode := ⟨root,q,root::far.history,.ringDuplicate 0⟩
  have farSource : source dst.tree = far := by
    simpa [far,List.foldl_append,realStep,fold_history,canonicalCenterRoot] using src
  have ⟨_,copyIn,copyEnd,_⟩ := cycle_return out root xs s q rootEx simple lifted (lift close)
  change copy ∈ out.canonicalChildren far at copyIn
  change out.canonicalChildren copy = [] at copyEnd
  rw [← farSource] at copyIn
  change RingTwoSidedDonors.follow? (xs ++ [s,q]) ⟨t,none⟩ = some dst at walk
  rw [← pathEq] at walk
  have ⟨pos,atQ⟩ := position_at_tip sp (c := ⟨t,none⟩) built rootIn (by simpa [canonicalCenterRoot] using rootIn)
    (fun i mem => (good i (pathEq ▸ mem)).inside) walk
  obtain ⟨sub,inc,live,prev,hist⟩ := pos
  obtain ⟨v,vm,vc⟩ := List.mem_map.mp ((all_sources sub.choose_spec).symm ▸ copyIn)
  obtain ⟨_,_,subV⟩ := child_tree sub.choose_spec vm
  have nilV := all_sources subV
  rw [vc,copyEnd] at nilV
  have endRows := leaf_rows (m := out) (List.map_eq_nil_iff.mp nilV) (vc ▸ carbonZ rootC)
  have next := next_carbon ad sub.choose_spec inc.choose_spec live (atQ ▸ endGood.inside) prev hist
    (atQ ▸ endGood.booked) (atQ ▸ endGood.used) (atQ ▸ endGood.carbon) vm (vc ▸ rootIn) (vc ▸ carbonZ rootC)
  have one : peel? out 1 (forwardTree dst.tree) = some (forwardTree v) := by simp [peel?,next,out]
  obtain ⟨i,rest,spEq⟩ : ∃ i rest, sp = i::rest := by cases xs with
    | nil => exact ⟨s,[],rfl⟩
    | cons a as => exact ⟨a,as++[s],rfl⟩
  have head : i = xs.headD s := by cases xs <;> simp_all [sp]
  rw [spEq] at walk
  obtain ⟨u,um,ua,peels⟩ := ExpandedMethylene.path ad built rootIn
    (fun a h => good a (pathEq ▸ List.mem_append_left [q] (spEq ▸ h))) endGood.inside endGood.carbon walk
  have len : (i::rest).length = xs.length+1 := by simp [← spEq,sp]
  refine ⟨t,u,built,um,ua.trans head,?_⟩
  change ∀ d, nuclear out d (forwardTree u) = (extend (xs.length+3-1) carbon).take (d+1)
  intro d
  have high := peel_rows peels (d+1)
  rw [peel_rows one d,endRows] at high
  rw [← extend_add,len] at high
  have seen := nuclear_prefix out (d := d) (f := (d+1)+(i::rest).length) (by omega) (forwardTree u)
  rw [len] at seen
  rw [← seen,high]
  congr 2

end SaturatedRingRay
assert_kernel_only SaturatedRingRay.rows
