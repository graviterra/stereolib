import PartnerTargetBranches

/-! Multiplicity and identities at both partner cuts after projection of bond 0–1. -/
namespace PartnerProjectedForks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerRingTopology PartnerProjectedPaths PartnerTetherForks PartnerHalogenSpheres PartnerPendantPaths
open PartnerPendantInventory PartnerTargetBranches PartnerCopyForks
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private edge policy projected root rootNodes root_children fixed_walk Fixed from PartnerCopyForks
open private valid_root layout projected_sources keep from PartnerProjectedPaths
open private select from PartnerMethyleneWalk
open private bound from PartnerRingTopology
open private realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private duplicate from PartnerTetherForks

private def retained (core once : Nat → Nat → Bool) (p : CanonicalBranchNode) (v : CanonicalSourceTree) :=
  if keep core once p (source v) then
    some (if core p.atom (source v).atom && (source v).provenance == .realAtom then RingCoreCopies.project core once v else v)
  else none

private theorem projected_list (core once) (p : CanonicalBranchNode) (cs : CanonicalSourceForest) :
    (RingCoreCopies.projectForest core once p cs).toList = cs.toList.filterMap (retained core once p) := by
  cases cs with
  | nil => rfl
  | cons v tail =>
    cases v with
    | node q kids =>
      have ih := projected_list core once p tail
      cases h : core p.atom q.atom <;> cases tag : q.provenance <;>
        simp [RingCoreCopies.projectForest,retained,source,h,tag,keep,RingCoreCopies.project,ih,CanonicalSourceForest.toList]
      split <;> simp_all [CanonicalSourceForest.toList,List.filterMap_cons,retained,source,keep] <;> split_ifs <;> grind
termination_by sizeOf cs

def partnerNode (n : Nat) (remote right : Bool) := if remote then farNode n right else target
def backAtom (remote : Bool) := if remote then 3 else 0

theorem inventory (n : Nat) (once high s right remote : Bool) {t p}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (walk : RingTwoSidedDonors.follow? (toPartner n remote right) ⟨projected s t,none⟩ = some p) :
    let v := partnerNode n remote right
    source p.tree = v ∧ View (molecularGraph n once high) p.tree ∧
    ((children p.tree).map source).Perm (nodes n v (backAtom remote) remote (if remote then once else s)) := by
  let m := molecularGraph n once high
  have inside := bound n once high
  have admit := PartnerRootTotal.admitted n once high
  obtain ⟨rid,valid⟩ := valid_root admit.1 inside built
  cases remote with
  | true =>
    obtain ⟨q,run,src,view,_⟩ := projected_walk admit inside built edge (policy s) _ (both_arrivals n once high right).2
    have eq : some p = some q := walk.symm.trans run
    cases eq
    refine ⟨src,view,?_⟩
    have fixed := fixed_walk _ (c := ⟨projected s t,none⟩) (show Fixed m s _ from Or.inr ⟨t,valid,rfl⟩) walk
    have raw := fork_children n once high right true
    have convertNodes : forkChildren n once right true = nodes n (farNode n right) 3 true once := by
      cases once <;> simp [forkChildren,nodes,first,offset,base,entry,ether,Nat.add_assoc]
    rw [convertNodes] at raw
    rcases fixed with orig|⟨⟨v,cs⟩,ok,eq⟩
    · exact (layout orig).1.trans (src ▸ raw)
    · rw [eq] at src ⊢
      change v = farNode n right at src
      subst v
      change ((RingCoreCopies.projectForest edge (policy s) (farNode n right) cs).toList.map source).Perm _
      rw [projected_sources]
      have arr := ((layout ok).1.trans raw).filter (keep edge (policy s) (farNode n right))
      convert arr using 1
      cases once <;> rfl
  | false =>
    obtain ⟨v,cs⟩ := t
    change v = root at rid
    subst v
    obtain ⟨u,mem,uid,ur,tail⟩ := select walk
    have same : (Cursor.enter ⟨projected s (.node root cs),none⟩ u) = p := Option.some.inj tail
    subst p
    change u ∈ (RingCoreCopies.projectForest edge (policy s) root cs).toList at mem
    rw [projected_list] at mem
    obtain ⟨old,hm,ret⟩ := List.mem_filterMap.mp mem
    have orig := (layout valid).2 old hm
    have candidates := ((layout valid).1.trans (root_children n once high)).mem_iff.mp (List.mem_map.mpr ⟨old,hm,rfl⟩)
    obtain ⟨v,kids⟩ := old
    change (if keep edge (policy s) root v then some (if edge root.atom v.atom && v.provenance == .realAtom
      then projected s (.node v kids) else .node v kids) else none) = some u at ret
    have sameSrc : source u = v := by split at ret <;> (try contradiction); split at ret <;> cases ret <;> rfl
    rw [sameSrc] at uid ur
    have vEq : v = target := by
      change v ∈ rootNodes n at candidates
      simp only [rootNodes,List.mem_cons,List.not_mem_nil,or_false] at candidates
      rcases candidates with eq|eq|eq|eq <;> first | exact eq | rw [eq] at ur; contradiction | rw [eq] at uid; simp [realStep,start] at uid <;> omega
    rw [vEq] at orig ret
    have gu : u = projected s (.node target kids) := by
      have : retained edge (policy s) root (.node target kids) = some (projected s (.node target kids)) := rfl
      exact Option.some.inj (ret.symm.trans this)
    change source u = target ∧ View _ u ∧ ((children u).map source).Perm (nodes n target 0 false s)
    rw [gu]
    refine ⟨rfl,.projection _ _ orig,?_⟩
    change ((RingCoreCopies.projectForest edge (policy s) target kids).toList.map source).Perm _
    rw [projected_sources]
    have arr := ((layout orig).1.trans (raw_target n once high)).filter (keep edge (policy s) target)
    convert arr using 1
    cases s <;> rfl

end PartnerProjectedForks
assert_kernel_only PartnerProjectedForks.inventory
