import PartnerSpareArms

/-! Exact keys at the two additional forks, including the rerooted cut at atom 0. -/
namespace PartnerNearForkKeys
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerSpareArms PartnerRingTopology PartnerTetherForks PartnerLocalPrefix PartnerPhysicalFork
open PartnerMolecularForkDecision PartnerPendantInventory PartnerPendantPaths PartnerProjectedPaths PartnerCorridorOrders
open private source children cut comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private edge policy projected root rootNodes root_children Fixed fixed_walk from PartnerCopyForks
open private valid_root layout projected_sources keep from PartnerProjectedPaths
open private core_carbon from PartnerForkLabels
open private carbon_copy perm_of_cover from PartnerMolecularForkDecision
open private duplicate from PartnerTetherForks
open private stack from TetraStereo.Engine.RingRationalLigand
open private bound from PartnerRingTopology
open private select from PartnerMethyleneWalk
open private follow_append from TetraStereo.Engine.RingRawForkExchange

def other (remote : Bool) := if remote then 4 else 1
def partnerRows (n : Nat) (high remote sup : Bool) :=
  PartnerMatchedFork.fork n (marker remote false high) (marker remote true high) (copies sup)
def nearRows (n : Nat) (high remote sup : Bool) (tail : Table) :=
  stack 6 (partnerRows n high remote sup :: extend (n+3) tail :: copies sup)

private theorem other_child {n once high remote right s t p}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (walk : RingTwoSidedDonors.follow? (nearPath n remote right) ⟨projected s t,none⟩ = some p) :
    ∃ u ∈ children p.tree, (source u).atom = other remote ∧ (source u).provenance = .realAtom ∧
      Realizes (molecularGraph n once high) u (partnerRows n high remote (if remote then once else s)) := by
  obtain ⟨q,k,run,read,rows⟩ := partner_key n once high right remote s built
  have path : toPartner n remote right = nearPath n remote right ++ [other remote] := by cases remote <;> rfl
  rw [path,follow_append,walk,Option.bind_some] at run
  obtain ⟨u,mem,id,tag,done⟩ := select run
  have eq : p.enter u = q := Option.some.inj done
  subst q
  have k := of_key read
  rw [rows] at k
  exact ⟨u,mem,id,tag,k⟩

private theorem assemble_near {m : RawMolecule} {n high remote sup tail t a b}
    (rootZ : (m.canonicalRule1aLabelAuthoritative? (source t)).map canonicalLabelValue = some 6)
    (am : a ∈ children t) (bm : b ∈ children t)
    (aid : (source a).atom = other remote) (real : (source a).provenance = .realAtom)
    (diff : (source b).atom ≠ other remote)
    (ka : Realizes m a (partnerRows n high remote sup))
    (kb : Realizes m b (extend (n+3) tail))
    (width : (children t).length = if sup then 2 else 3)
    (copy : sup = false → ∃ d ∈ children t, (source d).atom = other remote ∧
      (source d).provenance ≠ .realAtom ∧ Realizes m d [[([],6)]]) :
    Realizes m t (nearRows n high remote sup tail) := by
  have ab : a ≠ b := fun eq => diff (eq ▸ aid)
  cases sup with
  | true =>
    have perm : (children t).Perm [a,b] := perm_of_cover (by simp [ab])
      (by simpa using And.intro am bm) width
    exact assemble rootZ perm (.cons ka (.cons kb .nil))
  | false =>
    obtain ⟨d,dm,id,tag,kd⟩ := copy rfl
    have ad : a ≠ d := fun eq => tag (eq ▸ real)
    have bd : b ≠ d := fun eq => diff (eq ▸ id)
    have perm : (children t).Perm [a,b,d] := perm_of_cover (by simp [ab,ad,bd])
      (by simpa using And.intro am (And.intro bm dm)) width
    exact assemble rootZ perm (.cons ka (.cons kb (.cons kd .nil)))

theorem root_cut (n : Nat) (once high s right : Bool) {t u}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (mem : u ∈ children (projected s t)) (id : (source u).atom = start n right) :
    ∃ tail, Realizes (molecularGraph n once high) (cut (projected s t) u none) (nearRows n high false s tail) := by
  let m := molecularGraph n once high
  let c : Cursor := ⟨projected s t,none⟩
  have walk : RingTwoSidedDonors.follow? (nearPath n false right) c = some c := rfl
  obtain ⟨a,am,aid,ar,ka⟩ := other_child built walk
  obtain ⟨b,tail,bm,bid,kb⟩ := physical_spare n once high false right s built walk
  obtain ⟨p,cs⟩ := t
  obtain ⟨eq,valid⟩ := valid_root (PartnerRootTotal.admitted n once high).1 (bound ..) built
  change p = root at eq
  subst p
  let v := projected s (.node root cs)
  have arr : ((children v).map source).Perm ((rootNodes n).filter (keep edge (policy s) root)) := by
    change ((RingCoreCopies.projectForest edge (policy s) root cs).toList.map source).Perm _
    rw [projected_sources]
    exact ((layout valid).1.trans (root_children n once high)).filter _
  have kids : children (cut v u none) = (children v).erase u := by simp [cut,children]
  have notStart : start n right ≠ 1 := by cases right <;> (dsimp [start]; omega)
  have distinct : spare n false right ≠ start n right := by cases right <;> simp [spare,start]
  have spareOther : spare n false right ≠ 1 := by cases right <;> (dsimp [spare,start]; omega)
  have rm {z} (zm : z ∈ children v) (different : (source z).atom ≠ start n right) : z ∈ children (cut v u none) := by
    rw [kids,List.mem_erase_of_ne (show z ≠ u from fun e => different (e ▸ id))]
    exact zm
  refine ⟨tail,assemble_near ?_ (rm am (aid ▸ Ne.symm notStart)) (rm bm (bid ▸ distinct))
    aid ar (bid ▸ spareOther) ka kb ?_ ?_⟩
  · change (m.canonicalRule1aLabelAuthoritative? root).map canonicalLabelValue = some 6
    have z := core_carbon n once high 0 (by decide)
    simp [m,root,canonicalCenterRoot,canonicalRule1aLabelAuthoritative?,z,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
  · rw [kids,List.length_erase_of_mem mem]
    have size := arr.length_eq
    rw [List.length_map] at size
    rw [size]
    cases s <;> rfl
  · rintro rfl
    have cm : duplicate root 1 ∈ (rootNodes n).filter (keep edge (policy false) root) := by
      exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨d,dm,src⟩ := List.mem_map.mp (arr.mem_iff.mpr cm)
    have did : (source d).atom = 1 := src ▸ rfl
    have view : View m v := .projection _ _ valid
    exact ⟨d,rm dm (did ▸ Ne.symm notStart),did,by rw [src]; decide,
      carbon_copy ((view_layout view).2 d dm) src (by decide)⟩

theorem tether_fork (n : Nat) (once high s right : Bool) {t p}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (run : RingTwoSidedDonors.follow? (itinerary n right) ⟨projected s t,none⟩ = some p) :
    ∃ tail, Realizes (molecularGraph n once high) p.tree (nearRows n high true once tail) := by
  let m := molecularGraph n once high
  have walk : RingTwoSidedDonors.follow? (nearPath n true right) ⟨projected s t,none⟩ = some p := run
  obtain ⟨a,am,aid,ar,ka⟩ := other_child built walk
  obtain ⟨b,tail,bm,bid,kb⟩ := physical_spare n once high true right s built walk
  have admit := PartnerRootTotal.admitted n once high
  have inside := bound n once high
  obtain ⟨q,runQ,src,view,_⟩ := projected_walk admit inside built edge (policy s) _ (both_arrivals n once high right).1
  have eq : some p = some q := run.symm.trans runQ
  cases eq
  have valid := (valid_root admit.1 inside built).2
  have fixed := fixed_walk _ (c := ⟨projected s t,none⟩) (show Fixed m s _ from Or.inr ⟨t,valid,rfl⟩) run
  have raw := fork_children n once high right false
  have arr : ((children p.tree).map source).Perm (forkChildren n once right false) := by
    rcases fixed with orig|⟨⟨q,cs⟩,old,eq⟩
    · exact (layout orig).1.trans (src ▸ raw)
    · rw [eq] at src ⊢
      change q = nearNode n right at src
      subst q
      change ((RingCoreCopies.projectForest edge (policy s) (nearNode n right) cs).toList.map source).Perm _
      rw [projected_sources]
      have inv := ((layout old).1.trans raw).filter (keep edge (policy s) (nearNode n right))
      convert inv using 1
      cases once <;> rfl
  have notFour : spare n true right ≠ 4 := by dsimp [spare,side]; omega
  refine ⟨tail,assemble_near ?_ am bm aid ar (bid ▸ notFour) ka kb ?_ ?_⟩
  · have z := core_carbon n once high 3 (by decide)
    simp [src,nearNode,canonicalRule1aLabelAuthoritative?,z,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
  · have len := arr.length_eq
    cases once <;> simpa [forkChildren] using len
  · rintro rfl
    have cm : duplicate (nearNode n right) 4 ∈ forkChildren n false right false :=
      List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨d,dm,srcD⟩ := List.mem_map.mp (arr.mem_iff.mpr cm)
    exact ⟨d,dm,srcD ▸ rfl,by rw [srcD]; simp [duplicate],carbon_copy ((view_layout view).2 d dm) srcD (by decide)⟩
end PartnerNearForkKeys
assert_kernel_only PartnerNearForkKeys.root_cut
assert_kernel_only PartnerNearForkKeys.tether_fork
