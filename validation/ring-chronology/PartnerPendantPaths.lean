import PartnerPendantInventory

/-! All four alkyl arms in the actual projected molecule, with exact terminal
halogen, all explicit hydrogens, and both orientations of the donor approach. -/
namespace PartnerPendantPaths
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid PartnerDepth.Molecules RawRingClosure
open PartnerRingTopology PartnerHydrogenInventory PartnerTetherForks PartnerHalogenSpheres PartnerDonorBranches
open PartnerProjectedPaths PartnerMethyleneWalk PartnerPendantInventory PartnerCopyCorridor
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private bound path_chain open_piece from PartnerRingTopology
open private valid_root from PartnerProjectedPaths
open private select descend raw_hydrogen three from PartnerMethyleneWalk
open private Label from PartnerCopyCorridor
open private to_fork from PartnerTetherForks
open private follow_append from TetraStereo.Engine.RingRawForkExchange

private theorem ready_walk {n once high c d} (xs : List Nat) (r : Ready n once high c.tree)
    (old : ∀ a ∈ xs, a < 8*n+35) (walk : RingTwoSidedDonors.follow? xs c = some d) : Ready n once high d.tree := by
  induction xs generalizing c with
  | nil => cases walk; exact r
  | cons a xs ih =>
    obtain ⟨u,hm,id,real,tail⟩ := select walk
    exact ih (c := c.enter u) (descend r hm real (id.symm ▸ old a List.mem_cons_self))
      (fun b hb => old b (List.mem_cons_of_mem _ hb)) tail

/-- The directed component is exactly this many methylenes ending at a labelled leaf. -/
def AlkylPath (m : RawMolecule) (z k : Nat) (t : CanonicalSourceTree) : Prop :=
  ∃ tip, Corridor m k t tip ∧ Label m tip z ∧ children tip = []

private theorem physical_frame {n once high t u} (r : Ready n once high t)
    (atCH₂ : MethyleneAt n once high (source t).atom) (um : u ∈ children t) (oldU : (source u).atom < 8*n+35) :
    Label (molecularGraph n once high) t 6 ∧ ∃ h j, (children t).Perm [u,h,j] ∧
      Label (molecularGraph n once high) h 1 ∧ children h = [] ∧ Label (molecularGraph n once high) j 1 ∧ children j = [] := by
  obtain ⟨pos,old,z,num⟩ := atCH₂
  obtain ⟨h,hm,hid,hl,he⟩ := raw_hydrogen r old 0 (by omega)
  obtain ⟨j,jm,jid,jl,je⟩ := raw_hydrogen r old 1 (by omega)
  have freshH : 8*n+35 ≤ (source h).atom := by rw [hid]; omega
  have freshJ : 8*n+35 ≤ (source j).atom := by rw [jid]; omega
  have uj : u ≠ j := fun e => by rw [e] at oldU; omega
  have uh : u ≠ h := fun e => by rw [e] at oldU; omega
  have hj : h ≠ j := fun e => by rw [e,jid] at hid; omega
  have nd : [u,h,j].Nodup := by simp [uh,uj,hj]
  have sub : [u,h,j] ⊆ children t := by simpa using And.intro um (And.intro hm jm)
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp (nd.subperm sub)
  obtain ⟨⟨ret,_,order⟩,_⟩ := view_layout r.view
  have max := three r.generated pos
  have size := (List.filter_sublist (p := ret) (l := (molecularGraph n once high).canonicalChildren (source t))).length_le
  have len := order.length_eq
  simp only [List.length_map] at len
  have eq := sl.eq_of_length_le (by have := perm.length_eq; change l.length ≤ 3; omega)
  exact ⟨by simp [Label,canonicalRule1aLabelAuthoritative?,r.real,z],h,j,eq ▸ perm.symm,hl,he,jl,je⟩

private theorem straight {n once high z} (k i : Nat) {c d : Cursor} (r : Ready n once high c.tree)
    (here : (source c.tree).atom = i) (carbons : ∀ j < k, MethyleneAt n once high (i+j))
    (tip : 0 < i+k ∧ i+k < 8*n+35 ∧ (molecularGraph n once high).atomZAt (i+k) = z ∧
      (counts n once high).getD (i+k) 0 = 0 ∧ writtenValence n once (i+k) = 1)
    (run : RingTwoSidedDonors.follow? (List.range' (i+1) k) c = some d) :
    AlkylPath (molecularGraph n once high) z k c.tree := by
  induction k generalizing c i with
  | zero =>
    simp only [Nat.add_zero] at tip
    have budget := child_budget r (here.symm ▸ tip.1) (here.symm ▸ tip.2.1)
    rw [here,tip.2.2.2.1,tip.2.2.2.2] at budget
    exact ⟨c.tree,.atFork _,by simp [Label,canonicalRule1aLabelAuthoritative?,r.real,here,tip.2.2.1],
      List.length_eq_zero_iff.mp (by omega)⟩
  | succ k ih =>
    obtain ⟨u,um,uid,real,rest⟩ := select run
    have shape : MethyleneAt n once high (source c.tree).atom := by simpa [here] using carbons 0 (by omega)
    have small : (source u).atom < 8*n+35 := by rw [uid]; omega
    obtain ⟨carbon,h,j,arr,hl,he,jl,je⟩ := physical_frame r shape um small
    have shift (j : Nat) : i+1+j = i+(j+1) := by omega
    have path := ih (i+1) (c := c.enter u) (descend r um real small) uid
      (fun j hj => shift j ▸ carbons (j+1) (by omega)) (shift k ▸ tip) rest
    obtain ⟨f,chain,mark,ends⟩ := path
    exact ⟨f,.spacer carbon arr chain hl he jl je,mark,ends⟩

def toPartner (n : Nat) (remote right : Bool) := if remote then itinerary n right ++ [4] else [1]
def entry (n : Nat) (remote viaO : Bool) := base n remote + (if viaO then n+2 else 0)
def approach (n : Nat) (remote viaO right : Bool) :=
  toPartner n remote right ++ (if viaO then [entry n remote true] else [])
private def full (n : Nat) (remote viaO right : Bool) :=
  approach n remote viaO right ++ List.range' (first n remote viaO) (count n viaO+1)

private theorem bonded (n : Nat) (once high remote viaO right : Bool) :
    (0 :: full n remote viaO right).IsChain (Linked (molecularGraph n once high)) := by
  let p := if remote then 4 else 1
  let xs := if remote then itinerary n right else []
  let start := entry n remote viaO
  let steps := if viaO then n+3 else n+1
  have initial : (0 :: xs ++ [p]).IsChain (Linked (molecularGraph n once high)) := by
    cases remote with
    | true => exact to_fork n once high right
    | false =>
      apply List.isChain_pair.mpr
      exact ⟨⟨0,1,.double⟩,(skeleton n once high).withExplicitHydrogens_oldBond_mem _
        (by simp [skeleton]),by decide⟩
  have belongs : (⟨p,start,steps,none⟩ : Segment) ∈ segments n := by
    cases remote <;> cases viaO <;> simp [segments,p,start,entry,base,haloArm,alkeneArm,steps,Nat.add_assoc]
  have tail : (p :: List.range' start (steps+1)).IsChain (Linked (molecularGraph n once high)) := by
    apply path_chain
    intro e he
    apply (skeleton n once high).withExplicitHydrogens_oldBond_mem
    rw [heavy_bonds]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,belongs,by simpa [open_piece] using he⟩)
  have chain := (List.isChain_cons_split (R := Linked (molecularGraph n once high)) (a := 0)
    (l₁ := xs) (c := p) (l₂ := List.range' start (steps+1))).mpr ⟨initial,tail⟩
  have rep : full n remote viaO right = xs ++ p :: List.range' start (steps+1) := by
    cases remote <;> cases viaO <;> simp [full,approach,toPartner,xs,p,start,first,entry,offset,count,
      steps,List.append_assoc,List.range'_succ,Nat.add_assoc]
  rwa [rep]

private theorem simple (n : Nat) (remote viaO right : Bool) : (0 :: full n remote viaO right).Nodup := by
  cases remote <;> cases viaO <;> cases right <;>
    simp [full,approach,toPartner,itinerary,arm,span,entry,base,first,offset,count,start,
      tether,haloArm,alkeneArm,List.nodup_append,List.nodup_range',List.mem_range'_1] <;> grind

/-- Both entire alkyl subtrees exist on the actual sorted tree under any core
and copy predicate. The oxygen, when present, is the parent of the first carbon. -/
theorem physical_arm (n : Nat) (once high remote viaO right : Bool) {t}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) (core policy : Nat → Nat → Bool) :
    let m := molecularGraph n once high
    let view := RingCoreCopies.project core policy t
    ∃ c u, RingTwoSidedDonors.follow? (approach n remote viaO right) ⟨view,none⟩ = some c ∧
      u ∈ children c.tree ∧ (source u).atom = first n remote viaO ∧
      AlkylPath m (marker remote viaO high) (count n viaO) u := by
  intro m view
  let c0 : Cursor := ⟨view,none⟩
  have inside := bound n once high
  have admit := PartnerRootTotal.admitted n once high
  have path := real_itinerary m 0 _ inside (simple n remote viaO right) (bonded n once high remote viaO right)
  obtain ⟨d,walk,_,_,_⟩ := projected_walk admit inside built core policy _ path
  change RingTwoSidedDonors.follow? (full n remote viaO right) c0 = some d at walk
  rw [full,follow_append] at walk
  obtain ⟨c,run,fromC⟩ := Option.bind_eq_some_iff.mp walk
  obtain ⟨u,um,uid,real,rest⟩ := select fromC
  obtain ⟨root,valid⟩ := valid_root admit.1 inside built
  have rid : source c0.tree = canonicalCenterRoot 0 := by cases t; exact root
  have r0 : Ready n once high c0.tree := ⟨.projection _ _ valid,rid ▸ .root,rid ▸ rfl,
    by rw [rid]; simp [canonicalCenterRoot],by rw [rid]; simp [canonicalCenterRoot]⟩
  have old (a) (ha : a ∈ approach n remote viaO right) : a < 8*n+35 := by
    cases remote <;> cases viaO <;> cases right <;>
      simp [approach,toPartner,itinerary,arm,span,entry,base,start,tether,haloArm,alkeneArm,List.mem_range'_1] at ha <;> omega
  have ready := ready_walk _ r0 old run
  have tip := tip_data n once high remote viaO
  have small : (source u).atom < 8*n+35 := by rw [uid]; have := tip.2.1; omega
  exact ⟨c,u,run,um,uid,straight _ _ (c := c.enter u) (descend ready um real small) uid
    (carbon_run n once high remote viaO) tip rest⟩

end PartnerPendantPaths
assert_kernel_only PartnerPendantPaths.physical_arm
