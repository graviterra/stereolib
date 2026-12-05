import SaturatedRingRay
import SaturatedCarbonProfiles

/-! The physical Rule 1a fork at a fresh return to an H-bearing alkene
partner. Both carbon copies are derived from the written double bond. -/
namespace EndocyclicDoubleReturn
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open OpeningPriorityCertificate ExpandedMethylene RawRingClosure PartnerCorridorOrders MethyleneOpening
open private Position leaf from ExpandedMethylene
open private carbonZ position_at_tip from AlkylGraphPath
open private leaf_rows from SaturatedRingRay
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private stack singleton from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor
open private child child_seed expand realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut
open private deep_order from PartnerTetherForks
open private canonicalCopiesForBond flatMap_canonicalCopies_length_le incidentBondOrderSum_eq_sum
  eraseCanonicalParentCopy_length_lt_of_mem child_parent_copy_mem_rawCopies
  from TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber
open private total_after_expansion from PartnerDonorBranches
open private carbon one h_key from MethyleneOpening

def returnTable := stack 6 [carbon,carbon,one]

private theorem fork {m : RawMolecule} (ad : m.Admissible) {t} (pos : Position m t) {root}
    (rootC : m.atomAt? root = some (.aliphatic .C)) (look : m.atomAt? (source t).atom = some (.aliphatic .C))
    (used : m.incidentBondOrderSum (source t).atom = 3)
    (axis : m.withExplicitHydrogens.bondOrder (source t).atom root = 2)
    (fresh : root ≠ (source t).atom) (off : root ≠ (source t).parent)
    (seen : root ∈ (source t).history) (deep : 2 < (source t).history.length) (f : Nat) :
    nuclear m.withExplicitHydrogens (f+1) (forwardTree t) = returnTable := by
  let p := source t
  let out := m.withExplicitHydrogens
  have old : p.atom < m.atomCount := listGet?_eq_some_implies_lt _ _ _ look
  have rootIn : root < m.atomCount := listGet?_eq_some_implies_lt _ _ _ rootC
  have booked : m.hydrogenCountAt p.atom = 1 := by simp only [p,hydrogenCountAt,look,used]; rfl
  obtain ⟨built,⟨par,inc⟩,live,prev,history⟩ := pos
  have ex := PartnerRootTotal.expansion_admissible m ad
  have head : p.history.head? = some p.atom := by rw [out.canonicalChildren_history _ _ inc]; rfl
  have size := (flatMap_canonicalCopies_length_le out p head ex.1 ex.2 out.bonds (fun _ h => h)).trans_eq
    (incidentBondOrderSum_eq_sum out p.atom).symm
  have less : (out.canonicalChildCopies p).length < (out.bonds.flatMap (canonicalCopiesForBond out p)).length :=
    eraseCanonicalParentCopy_length_lt_of_mem p.parent _ (child_parent_copy_mem_rawCopies ex.1 ex.2 inc)
  have val : out.incidentBondOrderSum p.atom = 4 := by rw [total_after_expansion _ _ old,booked]; change m.incidentBondOrderSum (source t).atom + 1 = 4; omega
  have len := congrArg List.length (all_sources built.choose_spec)
  simp only [List.length_map] at len
  have w : (out.canonicalChildren p).length = (out.canonicalChildCopies p).length := by
    simp [canonicalChildren,CanonicalBranchNode.forcedLeaf,p,live]
  have bound : (children t).length ≤ 3 := by change (children t).length = (out.canonicalChildren p).length at len; omega
  have order : out.canonicalBondOrder p root = 2 := (deep_order out p root deep).trans axis
  have seeds (i) (h : i < 2) : (root,i) ∈ out.canonicalChildCopies p :=
    child_seed out p root i fresh off (by rw [show out.bondOrder p.atom root = 2 from axis]; decide) (order ▸ h)
  have pick (i) (h : i < 2) : ∃ u ∈ children t, source u = child p (root,i) := by
    apply List.mem_map.mp
    rw [all_sources built.choose_spec,expand out p (by simp [p,CanonicalBranchNode.forcedLeaf,live])]
    exact List.mem_map_of_mem (seeds i h)
  obtain ⟨x,xm,xc⟩ := pick 0 (by decide)
  obtain ⟨y,ym,yc⟩ := pick 1 (by decide)
  obtain ⟨h,hm,ha,hH⟩ := leaf ad built.choose_spec live old prev history 0 (by change 0 < m.hydrogenCountAt p.atom; omega)
  have xn : (source x).atom = root := xc ▸ rfl
  have yn : (source y).atom = root := yc ▸ rfl
  have xy : x ≠ y := by
    intro eq
    have bad := xc.symm.trans ((congrArg source eq).trans yc)
    simp [child,seen,p] at bad
  have freshH : m.atomCount ≤ (source h).atom := by rw [ha]; unfold hydrogen; omega
  have nd : [x,y,h].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    exact ⟨⟨xy,fun e => by rw [← e,xn] at freshH; omega⟩,⟨fun e => by rw [← e,yn] at freshH; omega,by simp⟩⟩
  have contained : [x,y,h] ⊆ children t := by simpa using And.intro xm (And.intro ym hm)
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp (nd.subperm contained)
  have same := sl.eq_of_length_le (by have := perm.length_eq; change l.length ≤ 3; omega)
  have kids : (children t).Perm [x,y,h] := same ▸ perm.symm
  have terminal {u} (mem : u ∈ children t) (atom : (source u).atom = root) (duplicate : (source u).forcedLeaf = true) :
      nuclear out f (forwardTree u) = carbon := by
    obtain ⟨_,_,sub⟩ := child_tree built.choose_spec mem
    have nil := all_sources sub
    simp only [canonicalChildren,duplicate,ite_true] at nil
    exact leaf_rows (List.map_eq_nil_iff.mp nil) (atom ▸ carbonZ rootC) f
  have rx := terminal xm xn (by simp [xc,child,p,seen,CanonicalBranchNode.forcedLeaf])
  have ry := terminal ym yn (by simp [yc,child,CanonicalBranchNode.forcedLeaf])
  have rh := h_key hH f
  have z := carbonZ look
  obtain ⟨q,cs⟩ := t
  change m.withExplicitHydrogens.atomZAt q.atom = 6 at z
  simp only [forwardTree,forward_children,nuclear,z,List.map_map]
  have permRows := kids.map (fun u => nuclear out f (forwardTree u))
  change nuclear out f (forwardTree h) = one at rh
  exact (stack_perm (x := 6) permRows).trans (by simp only [List.map_cons,List.map_nil,rx,ry,rh,returnTable])

/-- On the long route from root to partner the k internal atoms are
methylenes. The last edge back to root is the written stereogenic bond. -/
structure Ring (m : RawMolecule) (root : Nat) where
  first : Nat
  rest : List Nat
  partner : Nat
  simple : (root :: first :: rest ++ [partner]).Nodup
  edges : (root :: first :: rest ++ [partner]).IsChain (Linked m)
  doubleEdge : ∃ e ∈ m.bonds, e.connects partner root = true ∧ e.kind = .double
  rootCarbon : m.atomAt? root = some (.aliphatic .C)
  carbons : ∀ i ∈ first :: rest ++ [partner], m.atomAt? i = some (.aliphatic .C)
  internal : ∀ i ∈ first :: rest, m.incidentBondOrderSum i = 2
  partnerValence : m.incidentBondOrderSum partner = 3

def Ring.spacers {m root} (r : Ring m root) := r.rest.length+1

theorem rows {m : RawMolecule} {root} (ad : m.Admissible) (r : Ring m root) :
    ∃ t u, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧ (source u).atom = r.first ∧
      ∀ d, nuclear m.withExplicitHydrogens d (forwardTree u) = (extend r.spacers returnTable).take (d+1) := by
  let out := m.withExplicitHydrogens
  let sp := r.first :: r.rest
  have rootIn : root < m.atomCount := listGet?_eq_some_implies_lt _ _ _ r.rootCarbon
  have rootEx : root < out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  have lift {a b} (h : Linked m a b) : Linked out a b := by
    obtain ⟨e,mem,connection⟩ := h
    exact ⟨e,m.withExplicitHydrogens_oldBond_mem _ mem,connection⟩
  have lifted := r.edges.imp (fun _ _ e => lift e)
  have ex := PartnerRootTotal.expansion_admissible m ad
  obtain ⟨t,dst,built,walk,src,_⟩ := CappedDonorPaths.in_tree ex rootEx _ r.simple lifted
  change RingTwoSidedDonors.follow? (sp ++ [r.partner]) ⟨t,none⟩ = some dst at walk
  have inside (i) (h : i ∈ sp ++ [r.partner]) : i < m.atomCount := listGet?_eq_some_implies_lt _ _ _ (r.carbons i h)
  have ⟨pos,atom⟩ := position_at_tip sp (c := ⟨t,none⟩) built rootIn (by simpa [canonicalCenterRoot] using rootIn) inside walk
  have good (a) (mem : a ∈ r.first :: r.rest) : Spacer m a := by
    have h := List.mem_append_left [r.partner] mem
    refine ⟨inside a h,?_,r.internal _ mem,carbonZ (r.carbons _ h)⟩
    simp only [hydrogenCountAt,r.carbons _ h,r.internal _ mem]; rfl
  have partnerC := r.carbons r.partner (by simp)
  obtain ⟨u,um,ua,peels⟩ := ExpandedMethylene.path ad built rootIn good (inside r.partner (by simp)) (carbonZ partnerC) walk
  obtain ⟨e,mem,joins,kind⟩ := r.doubleEdge
  have axis : out.bondOrder r.partner root = 2 := by
    rw [out.bondOrder_eq_kind_of_mem_connects ex.1 ex.2 (m.withExplicitHydrogens_oldBond_mem _ mem) joins,kind]; rfl
  have avoid := (List.nodup_cons.mp r.simple).1
  have offQ : root ≠ r.partner := fun eq => avoid (by simp [eq])
  obtain ⟨xs,s,split⟩ : ∃ xs s, sp = xs ++ [s] := by
    cases h : sp.reverse with
    | nil => have := List.reverse_eq_nil_iff.mp h; simp [sp] at this
    | cons s ys => exact ⟨ys.reverse,s,by simpa using congrArg List.reverse h⟩
  have offS : root ≠ s := fun eq => avoid (show root ∈ sp ++ [r.partner] by rw [split]; simp [eq])
  change source dst.tree = (sp ++ [r.partner]).foldl realStep (canonicalCenterRoot root) at src
  rw [split] at src
  have far : source dst.tree = ⟨r.partner,s,r.partner::s::xs.reverse ++ [root],.realAtom⟩ := by
    simpa [List.foldl_append,realStep,fold_history,canonicalCenterRoot] using src
  have endRows := fork ad pos r.rootCarbon (atom ▸ partnerC) (atom ▸ r.partnerValence) (atom ▸ axis)
    (atom ▸ offQ) (by simpa only [far] using offS) (by simp [far]) (by simp [far])
  refine ⟨t,u,built,um,ua,?_⟩
  intro d
  have complete := peel_rows peels (d+1)
  rw [endRows] at complete
  have seen := nuclear_prefix out (d := d) (f := (d+1)+(r.first::r.rest).length) (by omega) (forwardTree u)
  exact seen.symm.trans (congrArg (List.take (d+1)) complete)

end EndocyclicDoubleReturn
assert_kernel_only EndocyclicDoubleReturn.rows
