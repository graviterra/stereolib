import TetraStereo.Engine.RingMultipleBondOrigins
import TetraStereo.OneCenter.CIPAuthoritativeMancudeTotality
import TetraStereo.UniversalProof.NextFrontier.NativeChronologicalChildMultiplicity

/-! Total constitutional component construction on every incidence cut of a
generated atom-centred occurrence tree, in either closure-distance frame. -/
namespace TetraStereo.Engine.RingSaturatedComponentTotal
open OneCenter RawMolecule RingDonorCentroid RingAuxiliaryClosureChoice RingRawForkExchange
open RingOccurrenceReachability
open LocalizedGenericMarkedRecalculation (GoodNode WellFormedBonds)
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.coreTree?
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private compare? duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private input_read tree_root unpack from TetraStereo.Engine.RingRawForkExchange
open private sources from TetraStereo.Engine.RingOccurrenceReachability

private theorem single_child {m : RawMolecule} (single : ∀ b ∈ m.bonds, b.kind = .single)
    {p q} (member : q ∈ m.canonicalChildren p) :
    q.provenance = .realAtom ∨ ∃ d, q.provenance = .ringDuplicate d := by
  have order (a b : Nat) : m.bondOrder a b ≤ 1 := by
    have direct (x y : Nat) : m.directedBondOrder x y ≤ 1 :=
      TetraStereo.UniversalProof.NativeChronologicalChildMultiplicity.single_raw_fold_le_one
        _ single x y 0 (by decide)
    unfold bondOrder
    split <;> first | exact Nat.zero_le _ | exact max_le (direct _ _) (direct _ _)
  unfold canonicalChildren at member
  split at member <;> try contradiction
  obtain ⟨copy,hcopy,rfl⟩ := List.mem_map.mp member
  have upper : m.canonicalBondOrder p copy.1 ≤ 1 := by
    unfold canonicalBondOrder
    split <;> (try split_ifs) <;> first | exact Nat.le_refl 1 | exact order _ _
  obtain ⟨_,_,_,index⟩ := m.canonicalChildCopies_source p copy hcopy
  have zero : copy.2 = 0 := by omega
  by_cases seen : copy.1 ∈ p.history
  · exact Or.inr ⟨canonicalHistoryDistance p copy.1,by simp [zero,seen]⟩
  · exact Or.inl (by simp [zero,seen])

private def Readable (m : RawMolecule) (metric : Metric) (view : CanonicalSourceTree)
    (focus : List Nat) : Nat → CanonicalSourceTree → Prop
  | 0,_ => False
  | fuel+1,t =>
    (∀ depth, ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b?
      (distance? metric view focus depth) (RingAlkeneAuxiliary.source t) true = some k) ∧
    ∀ u ∈ RingAlkeneAuxiliary.children t, Readable m metric view focus fuel u

private theorem later {m metric view focus k t} (ok : Readable m metric view focus k t)
    {b} (enough : k ≤ b) : Readable m metric view focus b t := by
  induction k generalizing b t with
  | zero => contradiction
  | succ k ih =>
    cases b with
    | zero => omega
    | succ b => exact ⟨ok.1,fun u hu => ih (ok.2 u hu) (by omega)⟩

private theorem component_total {m metric view focus fuel t}
    (ok : Readable m metric view focus fuel t) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, key? m metric view focus fuel depth back t = some k := by
  induction fuel generalizing depth back t with
  | zero => contradiction
  | succ f ih =>
    obtain ⟨k,hk⟩ := ok.1 depth
    have kids : ∃ ks, (RingAlkeneAuxiliary.children t).mapM (fun u => key? m metric view focus f
        (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u) = some ks := by
      apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
      intro u member
      exact ih (ok.2 u member) _ _
    obtain ⟨ks,hks⟩ := kids
    refine ⟨assembleCanonicalRule3Key k none (sortCanonicalRule3Keys ks),?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨ks,hks,Option.bind_eq_some_iff.mpr ⟨k,hk,rfl⟩⟩

private theorem reach_child {a c : Cursor} (path : Reach a c) {u}
    (member : u ∈ RingAlkeneAuxiliary.children c.tree) : Reach a (c.enter u) := by
  induction path with
  | here => exact .step member .here
  | step mem _ ih => exact .step mem (ih member)

private def CopyLabels (m : RawMolecule) : Prop :=
  ∀ p q, q ∈ m.canonicalChildren p → ∀ d, q.provenance = .multipleBondDuplicate d →
    ∃ label, m.canonicalRule1aLabelAuthoritative? q = some label

private theorem generation_readable {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (labels : CopyLabels m) {root view top}
    (whole : RingCoreCopies.occurrenceTree? m top (canonicalCenterRoot root) = some view)
    (metric : Metric) (focus : List Nat) {gen p} {c : Cursor}
    (sub : RingCoreCopies.occurrenceTree? m gen p = some c.tree) (occurs : Reach ⟨view,none⟩ c)
    (kind : p.provenance = .realAtom ∨ (∃ d, p.provenance = .ringDuplicate d) ∨
      ∃ d o label, p.provenance = .multipleBondDuplicate d ∧ bondOrigin? view p = some o ∧
        m.canonicalRule1aLabelAuthoritative? p = some label)
    (good : p.forcedLeaf = false → GoodNode m p) {fuel}
    (positive : 0 < fuel) (budget : m.atomCount+2 ≤ p.history.length+fuel) :
    Readable m metric view focus fuel c.tree := by
  induction gen generalizing p c fuel with
  | _ =>
    cases fuel with
    | zero => omega
    | succ f =>
      constructor
      · intro depth
        have eq := tree_root sub
        rw [eq]
        rcases kind with real | ⟨d,tag⟩ | ⟨d,o,label,tag,origin,read⟩
        · simp [canonicalRootKeyAuthoritativeWithRule1b?,canonicalRule1aLabelAuthoritative?,distance?,real]
        · have found := every_closure_origin well unique whole occurs (eq ▸ tag)
          rw [eq] at found
          simp [canonicalRootKeyAuthoritativeWithRule1b?,canonicalRule1aLabelAuthoritative?,distance?,tag,found]
        · simp [canonicalRootKeyAuthoritativeWithRule1b?,read,distance?,tag,origin]
      · intro u hu
        first
        | unfold RingCoreCopies.occurrenceTree? at sub
          split at sub <;> try contradiction
          rw [← Option.some.inj sub] at hu
          simp [RingAlkeneAuxiliary.children,CanonicalSourceForest.toList] at hu
        | obtain ⟨cs,built,eq⟩ := Option.bind_eq_some_iff.mp sub
          have member := hu
          rw [← Option.some.inj eq] at member
          simp only [RingAlkeneAuxiliary.children,unpack] at member
          obtain ⟨q,child,hq⟩ := RingRetainedUnitPass.forOutput built member
          have live : p.forcedLeaf = false := by
            cases h : p.forcedLeaf <;> simp_all [canonicalChildren]
          have valid : WellFormedBonds m := fun b mem => ⟨(well b mem).1,(well b mem).2.1⟩
          rename_i remaining ih
          apply ih (p := q) (c := c.enter u)
          · exact hq
          · exact reach_child occurs hu
          · cases tag : q.provenance with
            | realAtom => exact Or.inl rfl
            | ringDuplicate d => exact Or.inr (Or.inl ⟨d,rfl⟩)
            | phantom d => exact False.elim (m.canonicalChildren_provenance_ne_phantom p q child d tag)
            | multipleBondDuplicate d =>
              have src := tree_root sub
              have real : p.provenance = .realAtom := by
                cases h : p.provenance <;> simp [CanonicalBranchNode.forcedLeaf,h] at live ⊢
              have route := real_occurrence_located well unique whole occurs (src ▸ real)
              obtain ⟨o,origin⟩ := RingMultipleBondOrigins.represented_origin_total ⟨well,unique⟩ whole route
                (src ▸ child)
              obtain ⟨label,read⟩ := labels p q child d tag
              exact Or.inr (Or.inr ⟨d,o,label,rfl,origin,read⟩)
          · exact fun real => (good live).child valid child real
          · have bound := (good live).length_le
            omega
          · rw [m.canonicalChildren_history p q child,List.length_cons]
            omega

private theorem sides_readable {m metric view focus} {c dst : Cursor} (route : Reach c dst)
    {h b limit} (tree : Readable m metric view focus h c.tree)
    (back : ∀ t ∈ c.back, Readable m metric view focus b t)
    (order : h ≤ b) (budget : h+b ≤ limit) :
    ∀ s ∈ dst.sides, Readable m metric view focus limit s := by
  induction route generalizing h b with
  | here =>
    intro s member
    rcases List.mem_append.mp member with prev | next
    · exact later (back s (by simpa using prev)) (by omega)
    · cases h with
      | zero => contradiction
      | succ h => exact later (tree.2 s next) (by omega)
  | @step u dst c member _ ih =>
    cases h with
    | zero => contradiction
    | succ h =>
      apply ih (h := h) (b := b+1) (tree.2 u member) _ (by omega) (by omega)
      intro t ht
      change t ∈ some (RingAlkeneAuxiliary.cut c.tree u c.back) at ht
      have same : t = RingAlkeneAuxiliary.cut c.tree u c.back := by symm; simpa using ht
      subst t
      refine ⟨tree.1,?_⟩
      intro v hv
      simp only [RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children,unpack] at hv
      rcases List.mem_append.mp hv with prev | sibling
      · exact back v (by simpa using prev)
      · exact later (tree.2 v (List.mem_of_mem_erase sibling)) (by omega)

private theorem every_side_key_with_labels {m : RawMolecule} (admit : m.Admissible)
    (labels : CopyLabels m) {root} (inRange : root < m.atomCount)
    {gen view} (whole : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (route : Reach ⟨view,none⟩ c) {s} (member : s ∈ c.sides)
    (metric : Metric) (focus : List Nat) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, key? m metric view focus (2*m.atomCount+3) depth back s = some k := by
  have good : GoodNode m (canonicalCenterRoot root) :=
    ⟨by simp [canonicalCenterRoot],by simpa [canonicalCenterRoot] using inRange⟩
  have ok := generation_readable admit.1 admit.2 labels whole metric focus
    (c := ⟨view,none⟩) whole Reach.here (Or.inl rfl) (fun _ => good)
    (fuel := m.atomCount+1) (by omega) (by simp [canonicalCenterRoot]; omega)
  apply component_total _ depth back
  exact sides_readable route ok (b := m.atomCount+1) (by simp) (by omega) (by omega) s member

/-- Every incidence cut of every reached cursor produces a constitutional key
at the exact fuel used by the production reader. The incoming cut can pass back
through the construction root and out into another ligand. -/
theorem every_side_key {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (inRange : root < m.atomCount)
    {gen view} (whole : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (route : Reach ⟨view,none⟩ c) {s} (member : s ∈ c.sides)
    (metric : Metric) (focus : List Nat) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, key? m metric view focus (2*m.atomCount+3) depth back s = some k := by
  apply every_side_key_with_labels admit _ inRange whole route member metric focus depth back
  intro p q child d tag
  rcases single_child single child with r | ⟨_,r⟩ <;> simp [r] at tag

/-- A maximum written double-bond matching in each localized mancude component
suffices for all constitutional cuts, including cuts crossing the original
root. Both distance conventions use the same represented real occurrences. -/
theorem every_side_key_of_localized_matching {m : RawMolecule} (admit : m.Admissible)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m) {root} (inRange : root < m.atomCount)
    {gen view} (whole : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (route : Reach ⟨view,none⟩ c) {s} (member : s ∈ c.sides)
    (metric : Metric) (focus : List Nat) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, key? m metric view focus (2*m.atomCount+3) depth back s = some k := by
  have supported := AuthoritativeCIPMancudeTotality.mancudeRule1aSupported_of_localizedKekuleAdmissible
    m admit.1 admit.2 matching
  exact every_side_key_with_labels admit (fun _ q _ _ _ =>
    AuthoritativeCIPCursorSupport.canonicalRule1aLabelAuthoritative?_exists m supported q)
    inRange whole route member metric focus depth back

/-- Structural admission and an in-range root suffice to construct a tree
on which all incidence keys exist simultaneously, for every comparison focus. -/
theorem rooted_components_total {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (inRange : root < m.atomCount) :
    ∃ view, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some view ∧
      ∀ (c : Cursor), Reach ⟨view,none⟩ c → ∀ s ∈ c.sides, ∀ metric focus depth back,
        ∃ k, key? m metric view focus (2*m.atomCount+3) depth back s = some k := by
  obtain ⟨view,whole⟩ := root_tree_total (m := m)
    (fun b mem => ⟨(admit.1 b mem).1,(admit.1 b mem).2.1⟩) inRange
  exact ⟨view,whole,fun _ route _ mem => every_side_key admit single inRange whole route mem⟩

/-- On single-bond inputs the two explicit local intake guards characterize
key-table success completely. No successful key or distance read is assumed. -/
theorem keysAt_exists_iff {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (inRange : root < m.atomCount)
    {gen view} (whole : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (route : Reach ⟨view,none⟩ c) (path : List Nat) (metric : Metric) :
    let a := (RingAlkeneAuxiliary.source c.tree).atom
    let ns := m.writtenNeighbors a
    (∃ ks, keysAt? m root path metric view c = some ks) ↔
      (m.atomZAt a == 6 && ns.length == 4 && decide (RingSilentPair.Neighbors m a ns)) = true ∧
      (c.sides.all (RingAlkeneAuxiliary.donorHead m root path) &&
        decide ((c.sides.map fun s => (RingAlkeneAuxiliary.source s).atom).Perm ns)) = true := by
  dsimp only
  generalize firstEq : (m.atomZAt (RingAlkeneAuxiliary.source c.tree).atom == 6 &&
    (m.writtenNeighbors (RingAlkeneAuxiliary.source c.tree).atom).length == 4 &&
    decide (RingSilentPair.Neighbors m (RingAlkeneAuxiliary.source c.tree).atom
      (m.writtenNeighbors (RingAlkeneAuxiliary.source c.tree).atom))) = first
  generalize secondEq : (c.sides.all (RingAlkeneAuxiliary.donorHead m root path) &&
    decide ((c.sides.map fun s => (RingAlkeneAuxiliary.source s).atom).Perm
      (m.writtenNeighbors (RingAlkeneAuxiliary.source c.tree).atom))) = second
  cases first <;> cases second <;> simp [keysAt?,firstEq,secondEq,guard]
  apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
  intro s member
  obtain ⟨k,hk⟩ := every_side_key admit single inRange whole route member metric
    (RingAlkeneAuxiliary.source c.tree).history 1 view
  exact ⟨(_,k.constitutional),Option.bind_eq_some_iff.mpr ⟨k,hk,rfl⟩⟩

/-- After key construction the rank reader succeeds exactly when each Rule 1a
tie pairs matching real/duplicate slots. This guard is tested on every pair,
including pairs of constitutionally distinct ligands at the same focus. -/
theorem ranks_exist_iff (keys : List LigandKey) :
    (∃ rays, ranks? keys = some rays) ↔
    ∀ a ∈ keys, ∀ b ∈ keys,
      compareSparseCanonicalLayers compareCIPAtomicLabel a.2.rule1a b.2.rule1a = .eq →
      duplicateSlots a.2 = duplicateSlots b.2 := by
  constructor
  · rintro ⟨rs,built⟩ a ha b hb tied
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,hit⟩ := input_read built (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
    obtain ⟨row,read,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,order⟩ := input_read read hb
    by_contra mismatch
    simp [compare?,tied,mismatch,guard] at order
  · intro agrees
    apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
    rintro ⟨a,i⟩ hi
    have member := List.mem_iff_getElem?.mpr ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hi⟩
    have row : ∃ os, keys.mapM (fun b => compare? a.2 b.2) = some os := by
      apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
      intro b hb
      generalize cmp : compareSparseCanonicalLayers compareCIPAtomicLabel a.2.rule1a b.2.rule1a = o
      cases o with
      | eq => simp [compare?,cmp,agrees a member b hb cmp]
      | lt => simp [compare?,cmp]
      | gt => simp [compare?,cmp]
    obtain ⟨os,read⟩ := row
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨os,read,rfl⟩⟩

/-- From the admitted written molecule, construct the very view used by
`rawRanks?`. At every real site passing its physical intake guards, the key row
exists, and pairwise duplicate-slot alignment on Rule 1a ties is necessary and
sufficient for that public call to return ranks. -/
theorem raw_rank_criterion {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (inRange : root < m.atomCount) :
    ∃ view, RingAlkeneAuxiliary.coreTree? m root [] = some view ∧
      ∀ (c : Cursor), Reach ⟨view,none⟩ c →
      let n := RingAlkeneAuxiliary.source c.tree
      let path := n.history.reverse.tail
      let ns := m.writtenNeighbors n.atom
      n.provenance = .realAtom →
      (m.atomZAt n.atom == 6 && ns.length == 4 && decide (RingSilentPair.Neighbors m n.atom ns)) = true →
      (c.sides.all (RingAlkeneAuxiliary.donorHead m root path) &&
        decide ((c.sides.map fun s => (RingAlkeneAuxiliary.source s).atom).Perm ns)) = true →
      ∀ metric, ∃ ks, keysAt? m root path metric view c = some ks ∧
        ((∃ rs, rawRanks? m root path metric = some rs) ↔
          ∀ a ∈ ks, ∀ b ∈ ks,
            compareSparseCanonicalLayers compareCIPAtomicLabel a.2.rule1a b.2.rule1a = .eq →
            duplicateSlots a.2 = duplicateSlots b.2) := by
  obtain ⟨view,whole⟩ := root_tree_total (m := m)
    (fun b mem => ⟨(admit.1.1 b mem).1,(admit.1.1 b mem).2.1⟩) inRange
  have actual : RingAlkeneAuxiliary.coreTree? m root [] = some view := by
    simp [RingAlkeneAuxiliary.coreTree?,inRange,admit,whole]
  refine ⟨view,actual,?_⟩
  intro c route n path ns real first second metric
  obtain ⟨ks,read⟩ := (keysAt_exists_iff admit.1 single inRange whole route path metric).mpr ⟨first,second⟩
  have found := real_occurrence_located admit.1.1 admit.1.2 whole route real
  change RingTwoSidedDonors.follow? path ⟨view,none⟩ = some c at found
  refine ⟨ks,read,?_⟩
  simpa [rawRanks?,actual,found,read] using ranks_exist_iff ks

end TetraStereo.Engine.RingSaturatedComponentTotal

assert_kernel_only TetraStereo.Engine.RingSaturatedComponentTotal.every_side_key
assert_kernel_only TetraStereo.Engine.RingSaturatedComponentTotal.every_side_key_of_localized_matching
assert_kernel_only TetraStereo.Engine.RingSaturatedComponentTotal.rooted_components_total
assert_kernel_only TetraStereo.Engine.RingSaturatedComponentTotal.keysAt_exists_iff
assert_kernel_only TetraStereo.Engine.RingSaturatedComponentTotal.ranks_exist_iff
assert_kernel_only TetraStereo.Engine.RingSaturatedComponentTotal.raw_rank_criterion
