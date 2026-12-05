import TetraStereo.Engine.RingAuxiliaryClosureChoice
import TetraStereo.Engine.RingOccurrenceOrder

/-! Which directed components can carry a tetrahedral dependency back
towards the primary root of a fixed occurrence tree? -/
namespace TetraStereo.Engine.RingDonorDemand
open OneCenter RawMolecule RingCoreDirection RingDonorCentroid RingTwoSidedDonors
open RingAuxiliaryClosureChoice RingAlkeneDonors
open private rule1aValueCompareTrans from TetraStereo.OneCenter.CanonicalRule3Hierarchy
open private RingAuxiliaryClosureChoice.compare? RingAuxiliaryClosureChoice.branch?
  RingAuxiliaryClosureChoice.strictFrame? from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private needsProfile from TetraStereo.Engine.RingTwoSidedDonors
open private tied_counts small_below balance child_lt from TetraStereo.Engine.RingDonorCentroid
open private RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source RingAlkeneAuxiliary.coreTree?
  RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.component? from TetraStereo.Engine.RingAlkeneAuxiliary
open private Increasing increasing_projected projected from TetraStereo.Engine.RingOccurrenceOrder

private abbrev kids := RingAlkeneAuxiliary.children
private abbrev src := RingAlkeneAuxiliary.source
private abbrev Tree := CanonicalSourceTree

private local instance : Std.TransCmp compareCanonicalBranchKeys := by
  haveI : Std.TransCmp compareRule1aValue := rule1aValueCompareTrans
  have label : compareCIPAtomicLabel = Ordering.byKey canonicalLabelValue compareRule1aValue :=
    funext fun a => funext fun b => compareCIPAtomicLabel_eq_compare_labelValue a b
  unfold compareCanonicalBranchKeys compareSparseCanonicalLayers compareSparseCanonicalLayer
    compareSparseCanonicalEntry compareCanonicalPath compareRule1bRootDistance
  rw [label]
  infer_instance

private def wins (xs : List LigandKey) (k : CanonicalBranchKey) :=
  xs.countP fun x => compareCanonicalBranchKeys k x.2 == .gt

private theorem wins_strict (keys : List LigandKey) (a b : LigandKey) (hb : b ∈ keys)
    (gt : compareCanonicalBranchKeys a.2 b.2 = .gt) : wins keys b.2 < wins keys a.2 := by
  have mono (ys : List LigandKey) : wins ys b.2 ≤ wins ys a.2 := by
    apply List.countP_mono_left
    intro x _ h
    exact beq_iff_eq.mpr (Std.TransCmp.gt_trans gt (beq_iff_eq.mp h))
  have perm := List.perm_cons_erase hb
  have changeCount (k : CanonicalBranchKey) : wins keys k = wins (b :: keys.erase b) k :=
    perm.countP_eq _
  rw [changeCount,changeCount]
  have self := Std.ReflCmp.compare_self (cmp := compareCanonicalBranchKeys) (a := b.2)
  have le := mono (keys.erase b)
  simp [wins,gt,self] at le ⊢
  omega

private theorem row_count (xs : List LigandKey) (k : CanonicalBranchKey) {row}
    (ok : xs.mapM (fun x => RingAuxiliaryClosureChoice.compare? k x.2) = some row) :
    row.count .gt = wins xs k := by
  have h := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ ok
  clear * - h
  induction h with
  | nil => rfl
  | cons h _ ih =>
    have eqn := compared_key h
    simp [wins,List.count_cons,List.countP_cons,eqn] at ih ⊢
    exact ih

private theorem slot_key {keys rs} (ok : ranks? keys = some rs) {r : Ray} (hr : r ∈ rs) :
    ∃ i k, r.child = some i ∧ keys[i]? = some (r.atom,k) ∧ r.priority = wins keys k := by
  obtain ⟨⟨⟨atom,k⟩,i⟩,mem,h⟩ := RingRetainedUnitPass.forOutput ok hr
  obtain ⟨row,built,endRow⟩ := Option.bind_eq_some_iff.mp h
  cases endRow
  exact ⟨i,k,rfl,List.mk_mem_zipIdx_iff_getElem?.mp mem,row_count keys k built⟩

/-- A profile request in the actual count-of-wins table has a physically
distinct partner. Its two complete primary keys tie through Rule 1a. -/
theorem requested_keys {keys rs i} (ok : ranks? keys = some rs) (need : needsProfile rs i = true) :
    ∃ j a b : Nat, ∃ k l : CanonicalBranchKey, a ≠ b ∧ i ≠ j ∧
      keys[i]? = some (a,k) ∧ keys[j]? = some (b,l) ∧ tied k l := by
  obtain ⟨u,hu,used⟩ := List.any_eq_true.mp need
  obtain ⟨index,pair⟩ := (by simpa only [Bool.and_eq_true] using used : _ ∧ _)
  obtain ⟨v,hv,linked⟩ := List.any_eq_true.mp pair
  obtain ⟨diff,eqn⟩ := (by simpa only [Bool.and_eq_true] using linked : _ ∧ _)
  have atoms : u.atom ≠ v.atom := by simpa using diff
  have score : u.priority = v.priority := beq_iff_eq.mp eqn
  obtain ⟨p,k,up,hk,wk⟩ := slot_key ok hu
  obtain ⟨j,l,vj,hl,wl⟩ := slot_key ok hv
  have ei : p = i := Option.some.inj (up.symm.trans (beq_iff_eq.mp index))
  subst p
  have distinct : i ≠ j := by
    rintro rfl
    exact atoms (congrArg Prod.fst (Option.some.inj (hk.symm.trans hl)))
  have same : compareCanonicalBranchKeys k l = .eq := by
    cases cmp : compareCanonicalBranchKeys k l with
    | eq => rfl
    | gt =>
      have lt : wins keys l < wins keys k := wins_strict keys (u.atom,k) (v.atom,l) (List.mem_of_getElem? hl) cmp
      omega
    | lt =>
      have lt : wins keys k < wins keys l := wins_strict keys (v.atom,l) (u.atom,k) (List.mem_of_getElem? hk) (Std.OrientedCmp.gt_of_lt cmp)
      omega
  refine ⟨j,u.atom,v.atom,k,l,atoms,distinct,hk,hl,?_⟩
  unfold tied
  cases h : compareSparseCanonicalLayers compareCIPAtomicLabel k.rule1a l.rule1a <;>
    simp_all [compareCanonicalBranchKeys,compareLex,Ordering.byKey]

private theorem aligned_at {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys)
    {i : Nat} {y} (atIndex : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at atIndex
  | cons one _ ih =>
    cases i with
    | zero => simp at atIndex; subst y; exact ⟨_,rfl,one⟩
    | succ i =>
      obtain ⟨x,idx,hx⟩ := ih (by simpa using atIndex : _[i]? = some y)
      exact ⟨x,by simpa using idx,hx⟩

private theorem key_cuts {m root path metric view c keys}
    (ok : keysAt? m root path metric view c = some keys) :
    List.Forall₂ (fun s (k : LigandKey) => (src s).atom = k.1 ∧ nodes s = k.2.nodeCount) c.sides keys := by
  unfold keysAt? at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  apply List.Forall₂.imp _ (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ ok)
  intro s k h
  obtain ⟨key,hit,eqn⟩ := Option.bind_eq_some_iff.mp h
  cases eqn
  exact ⟨rfl,(component_count _ _ _ _ _ _ _ _ _ hit).symm⟩

/-- Every physically requested stereo profile has a different ligand of
equal occurrence count, for either closure metric, on the actual cuts. -/
theorem requested_partner {m root path metric view c keys rs i}
    (ok : keysAt? m root path metric view c = some keys) (rank : ranks? keys = some rs)
    (need : needsProfile rs i = true) :
    ∃ (j : Nat) (u v : Tree), c.sides[i]? = some u ∧ c.sides[j]? = some v ∧
      (src u).atom ≠ (src v).atom ∧ nodes u = nodes v := by
  obtain ⟨j,a,b,k,l,diff,_,hk,hl,tie⟩ := requested_keys rank need
  obtain ⟨u,idx,atom,mass⟩ := aligned_at (key_cuts ok) hk
  obtain ⟨v,jdx,other,total⟩ := aligned_at (key_cuts ok) hl
  exact ⟨j,u,v,idx,jdx,by simpa [atom,other] using diff,mass.trans ((tied_counts tie).trans total.symm)⟩

private theorem no_return_slot {m root path metric view c keys rs b}
    (ok : keysAt? m root path metric view c = some keys) (rank : ranks? keys = some rs)
    (back : c.back = some b) (small : nodes c.tree ≤ nodes b) : needsProfile rs 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro need
  obtain ⟨j,u,v,h0,hj,distinct,eqn⟩ := requested_partner ok rank need
  have e : b = u := by simpa [Cursor.sides,back] using h0
  subst u
  have hv := List.mem_of_getElem? hj
  rcases (show v = b ∨ v ∈ kids c.tree by simpa [Cursor.sides,back] using hv) with rfl | child
  · exact distinct rfl
  · have lt := child_lt c child
    omega

private theorem branch_independent (m : RawMolecule) (view : Tree) (root : Nat) (dist)
    (d depth : Nat) (t : Tree) (inc : Increasing t)
    (later : (src view).history.length < (src t).history.length) :
    RingAuxiliaryClosureChoice.branch? m view root .withheld dist d depth t =
      RingAuxiliaryClosureChoice.branch? m view root .measured dist d depth t := by
  induction d generalizing depth t with
  | zero => rfl
  | succ d ih =>
    obtain ⟨lengths,below⟩ := inc
    have ne : src t ≠ src view := by rintro h; rw [h] at later; omega
    have same := RingFrameTransport.mapM_congr_mem
      (RingAuxiliaryClosureChoice.branch? m view root .withheld dist d (depth+1))
      (RingAuxiliaryClosureChoice.branch? m view root .measured dist d (depth+1)) (kids t)
      (fun u hu => ih _ u (below u hu) (later.trans (lengths u hu)))
    have frame : RingAuxiliaryClosureChoice.strictFrame? m view root .withheld (src t) =
        RingAuxiliaryClosureChoice.strictFrame? m view root .measured (src t) := by
      simp [src] at ne
      simp [RingAuxiliaryClosureChoice.strictFrame?,ne,src]
    simp only [kids] at same
    simp only [src] at frame
    simp only [RingAuxiliaryClosureChoice.branch?,same,frame]

private theorem forward_cursor {path c dst} (ok : follow? path c = some dst) :
    Reach c dst := by
  induction path generalizing c with
  | nil => simp [follow?] at ok; subst dst; exact .here
  | cons a rest ih =>
    unfold follow? at ok
    split at ok
    · rename_i u found
      have mem := List.mem_filter.mp (found ▸ List.mem_cons_self :
        u ∈ (kids c.tree).filter (fun z => !(src z).forcedLeaf && (src z).atom == a))
      exact .step mem.1 (ih ok)
    · contradiction

private theorem forward_history {c dst : Cursor} (walk : Reach c dst) (inc : Increasing c.tree) :
    Increasing dst.tree ∧ (src c.tree).history.length ≤ (src dst.tree).history.length := by
  induction walk with
  | here => exact ⟨inc,le_rfl⟩
  | step mem _ ih =>
    obtain ⟨lengths,below⟩ := inc
    obtain ⟨good,le⟩ := ih (below _ mem)
    exact ⟨good,(lengths _ mem).le.trans le⟩




private theorem local_independent {m root path metric view c}
    (inc : Increasing c.tree) (lengths : (src view).history.length ≤ (src c.tree).history.length)
    (size : ∀ b, c.back = some b → nodes c.tree ≤ nodes b) :
    RingAuxiliaryClosureChoice.planAt? m root path metric .withheld view c =
      RingAuxiliaryClosureChoice.planAt? m root path metric .measured view c := by
  unfold RingAuxiliaryClosureChoice.planAt?
  cases keys : keysAt? m root path metric view c with
  | none => rfl
  | some ks =>
    cases rank : ranks? ks with
    | none => simp [bind,rank]
    | some rs =>
      simp only [Option.bind_some,bind,pure,rank]
      congr 1
      apply RingFrameTransport.mapM_congr_mem
      intro (s,i) mem
      by_cases requested : needsProfile rs i
      · have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp mem
        have child : s ∈ kids c.tree := by
          cases back : c.back with
          | none => simpa [Cursor.sides,back] using List.mem_of_getElem? atIndex
          | some b =>
            cases i with
            | zero => simp [no_return_slot keys rank back (size b back)] at requested
            | succ i =>
              apply List.mem_of_getElem? (i := i)
              simpa [Cursor.sides,back] using atIndex
        obtain ⟨lt,sub⟩ := inc
        simp [requested,branch_independent m view root _ _ _ s (sub s child) (lengths.trans_lt (lt s child))]
      · simp [requested]

/-- A primary ligand is listed exactly when its physical slot is requested
by the constitutional rank table. No geometry or auxiliary hand is used. -/
def requestedAtRoot? (m : RawMolecule) (root : Nat) (metric : Metric) : Option (List Nat) := do
  guard (RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single))
  let view ← RingAlkeneAuxiliary.coreTree? m root []
  let ks ← keysAt? m root [] metric view ⟨view,none⟩
  let rs ← ranks? ks
  return (kids view).zipIdx.filterMap fun (u,i) =>
    if !(src u).forcedLeaf && needsProfile rs i then some (src u).atom else none

private theorem root_increasing {m root view} (ok : RingAlkeneAuxiliary.coreTree? m root [] = some view) :
    Increasing view := by
  unfold RingAlkeneAuxiliary.coreTree? at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp ok
  exact increasing_projected m (fun _ _ => false) (fun _ _ => false) _ _ _ tree false

private theorem below_request {m root outer first suffix aux ids}
    (requests : requestedAtRoot? m root outer = some ids) (used : first ∈ ids) :
    RingAuxiliaryClosureChoice.plan? m root (first::suffix) aux .withheld =
      RingAuxiliaryClosureChoice.plan? m root (first::suffix) aux .measured := by
  unfold requestedAtRoot? at requests
  obtain ⟨_,_,requests⟩ := Option.bind_eq_some_iff.mp requests
  obtain ⟨view,built,requests⟩ := Option.bind_eq_some_iff.mp requests
  obtain ⟨ks,compiled,requests⟩ := Option.bind_eq_some_iff.mp requests
  obtain ⟨rs,rank,requests⟩ := Option.bind_eq_some_iff.mp requests
  cases requests
  obtain ⟨⟨u,i⟩,slot,selected⟩ := List.mem_filterMap.mp used
  have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp slot
  change (if !(src u).forcedLeaf && needsProfile rs i then some (src u).atom else none) = some first at selected
  split at selected <;> try contradiction
  rename_i yes
  obtain rfl := Option.some.inj selected.symm
  have real : (src u).forcedLeaf = false := by simpa using (Bool.and_eq_true_iff.mp yes).1
  have need := (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨j,a,b,aAt,bAt,diff,mass⟩ := requested_partner compiled rank need
  change (kids view)[i]? = some a at aAt
  obtain rfl := Option.some.inj (atIndex.symm.trans aAt)
  have member := List.mem_of_getElem? atIndex
  have other : b ∈ (kids view).erase u :=
    (List.mem_erase_of_ne (show b ≠ u by rintro rfl; exact diff rfl)).mpr (List.mem_of_getElem? bAt)
  let origin : Cursor := ⟨view,none⟩
  have small : nodes u ≤ nodes (RingAlkeneAuxiliary.cut view u none) := by
    have side : b ∈ kids (RingAlkeneAuxiliary.cut view u none) := by
      simpa [RingAlkeneAuxiliary.cut,kids,RingAlkeneAuxiliary.children] using other
    have lt := child_lt (⟨RingAlkeneAuxiliary.cut view u none,none⟩ : Cursor) side
    rw [mass]; exact lt.le
  unfold RingAuxiliaryClosureChoice.plan?
  by_cases admission : RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single)
  · simp only [admission,guard,built,bind,pure,Option.bind_some,if_true]
    unfold follow?
    split
    · rename_i t found
      have passing : u ∈ (kids view).filter (fun z => !(src z).forcedLeaf && (src z).atom == (src u).atom) :=
        List.mem_filter.mpr ⟨member,by simp [real]⟩
      have eqn : u = t := by simpa [found] using passing
      subst t
      cases h : follow? suffix (origin.enter u) with
      | none => rfl
      | some c =>
        have walk := forward_cursor h
        have growth := forward_history (.step (c := origin) member walk) (root_increasing built)
        obtain ⟨back,atBack,dominance⟩ := small_below walk rfl small
        have answer := local_independent (m := m) (view := view) (root := root) (path := (src u).atom::suffix)
          (metric := aux) growth.1 growth.2 (fun b hb => by
            obtain rfl := Option.some.inj (atBack.symm.trans hb); exact dominance)
        simpa [origin,h] using answer
    · rfl
  · simp [admission,guard]

/-- With any closure metric at the primary tetrahedron, and either metric
at the auxiliary, publishing its construction root's hand has no effect
anywhere inside a primary ligand whose stereo profile was requested. This
also preserves refusals and undefined geometry. -/
theorem requested_auxiliary_independent {m root outer first ids}
    (requests : requestedAtRoot? m root outer = some ids) (used : first ∈ ids)
    (suffix : List Nat) (aux : Metric) (g : SpatialConfiguration) :
    RingAuxiliaryClosureChoice.fromRaw? m g root (first::suffix) aux .withheld =
      RingAuxiliaryClosureChoice.fromRaw? m g root (first::suffix) aux .measured := by
  simp only [RingAuxiliaryClosureChoice.fromRaw?,below_request requests used]

/-- At the original tetrahedron the whole raw query is independent of
publishing its own hand, for every molecule, geometry and metric. -/
theorem primary_independent (m : RawMolecule) (root : Nat) (metric : Metric) (g : SpatialConfiguration) :
    RingAuxiliaryClosureChoice.fromRaw? m g root [] metric .withheld =
      RingAuxiliaryClosureChoice.fromRaw? m g root [] metric .measured := by
  unfold RingAuxiliaryClosureChoice.fromRaw? RingAuxiliaryClosureChoice.plan?
  by_cases admission : RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single)
  · simp only [admission,guard,bind,pure,Option.bind_some,if_true]
    cases ok : RingAlkeneAuxiliary.coreTree? m root [] with
    | none => rfl
    | some view =>
      simp only [follow?,Option.bind_some]
      rw [local_independent (c := ⟨view,none⟩) (root_increasing ok) le_rfl (by simp)]
  · simp [admission,guard]

end TetraStereo.Engine.RingDonorDemand
assert_kernel_only TetraStereo.Engine.RingDonorDemand.requested_keys
assert_kernel_only TetraStereo.Engine.RingDonorDemand.requested_auxiliary_independent
assert_kernel_only TetraStereo.Engine.RingDonorDemand.primary_independent
