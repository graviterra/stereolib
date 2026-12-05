import TetraStereo.Engine.RingAuxiliaryClosureChoice
import TetraStereo.UniversalProof.NextFrontier.NativePhysicalChildTransport
import TetraStereo.OneCenter.CanonicalRule3HierarchyPermutation

/-! Transport a constitutional comparison of two generated cuts under an
automorphism of the raw atom and bond records. The closure-origin lookups
are made in the actual views supplied to the production component reader. -/
namespace TetraStereo.Engine.RingRawForkExchange
open OneCenter RawMolecule RingAuxiliaryClosureChoice
open TetraStereo.UniversalProof.NativePhysicalChildTransport
open private RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children
  RingAlkeneAuxiliary.cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private mapM_perm from TetraStereo.Engine.RingActivePairs

private def Paired {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) :=
  ∃ zs, List.Forall₂ R xs zs ∧ zs.Perm ys

private theorem paired_read {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {xs : List α} {ys : List β} (pairs : Paired R xs ys) (f : α → Option γ) (g : β → Option δ)
    (step : ∀ a b, R a b → ∀ x y, f a = some x → g b = some y → S x y)
    {as bs} (left : xs.mapM f = some as) (right : ys.mapM g = some bs) : Paired S as bs := by
  obtain ⟨zs,rel,perm⟩ := pairs
  obtain ⟨vs,ok,hp⟩ := mapM_perm perm right
  refine ⟨vs,?_,hp⟩
  clear right hp perm
  induction rel generalizing as vs with
  | nil => simp_all
  | @cons a b xs zs head _ ih =>
    cases ha : f a <;> cases hb : g b <;> cases hs : xs.mapM f <;> cases ht : zs.mapM g <;>
      simp [List.mapM_cons,ha,hb,hs,ht] at left ok
    subst as; subst vs
    exact .cons (step _ _ head _ _ ha hb) (ih hs _ ht)

private def Aligned (σ : Nat ≃ Nat) : Nat → CanonicalSourceTree → CanonicalSourceTree → Prop
  | 0,_,_ => True
  | d+1,t,u => RingAlkeneAuxiliary.source u = mapNode σ (RingAlkeneAuxiliary.source t) ∧
    Paired (Aligned σ d) (RingAlkeneAuxiliary.children t) (RingAlkeneAuxiliary.children u)

private theorem child_pairs {m σ} (raw : RawAutomorphism m σ) (p : CanonicalBranchNode) :
    Paired (fun a b => b = mapNode σ a) (m.canonicalChildren p) (m.canonicalChildren (mapNode σ p)) := by
  refine ⟨_,?_,canonicalChildren_perm raw p⟩
  induction m.canonicalChildren p with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

private theorem unpack (xs : List CanonicalSourceTree) : (CanonicalSourceForest.ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih => exact congrArg (t :: ·) ih

private theorem generated {m σ} (raw : RawAutomorphism m σ) (gen fuel : Nat) (p : CanonicalBranchNode)
    {t u} (lt : RingCoreCopies.occurrenceTree? m gen p = some t)
    (rt : RingCoreCopies.occurrenceTree? m gen (mapNode σ p) = some u) : Aligned σ fuel t u := by
  induction gen generalizing fuel p t u with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at lt rt
    split at lt <;> try contradiction
    split at rt <;> try contradiction
    cases lt; cases rt
    cases fuel with
    | zero => trivial
    | succ d => exact ⟨rfl,[],.nil,.nil⟩
  | succ gen ih =>
    obtain ⟨xs,hx,ex⟩ := Option.bind_eq_some_iff.mp lt
    obtain ⟨ys,hy,ey⟩ := Option.bind_eq_some_iff.mp rt
    cases ex; cases ey
    cases fuel with
    | zero => trivial
    | succ d =>
      refine ⟨rfl,?_⟩
      simp only [RingAlkeneAuxiliary.children,unpack]
      exact paired_read (child_pairs raw p) _ _ (fun a _ eq x y lx ry => ih d a lx (eq ▸ ry)) hx hy

private theorem common_map (σ : Nat ≃ Nat) (xs ys : List Nat) :
    CanonicalComparisonFrame.commonPrefixLength (xs.map σ) (ys.map σ) =
    CanonicalComparisonFrame.commonPrefixLength xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys => simp [CanonicalComparisonFrame.commonPrefixLength,ih]

private theorem first_index_map (σ : Nat ≃ Nat) (a : Nat) (xs : List Nat) :
    firstNatIndex? (σ a) (xs.map σ) = firstNatIndex? a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases eq : x = a <;> simp [firstNatIndex?,eq,ih]

private theorem bond_address_map (σ : Nat ≃ Nat) (p : CanonicalBranchNode) :
    bondAddress? (mapNode σ p) = (bondAddress? p).map (List.map σ) := by
  simp only [bondAddress?,Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,mapNode,
    ← List.map_reverse,first_index_map]
  cases firstNatIndex? p.atom p.history.reverse <;> simp [List.map_take]

private theorem distance_agrees (σ : Nat ≃ Nat) (metric : Metric) (view other : CanonicalSourceTree)
    (focus : List Nat) (depth : Nat) (p : CanonicalBranchNode) (a b : Nat)
    (left : distance? metric view focus depth p = some a)
    (right : distance? metric other (focus.map σ) depth (mapNode σ p) = some b) : a = b := by
  cases prov : p.provenance <;>
    simp only [distance?,mapNode,prov,Option.pure_def,Option.some.injEq] at left right
  case realAtom => exact left.symm.trans right
  case multipleBondDuplicate =>
    obtain ⟨x,hx,eqx⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨y,hy,eqy⟩ := Option.bind_eq_some_iff.mp right
    have path := (bond_origin_valid hy).2.2
    change bondAddress? (mapNode σ p) = some y.history.reverse at path
    rw [bond_address_map,(bond_origin_valid hx).2.2] at path
    have hist : y.history = x.history.map σ := by
      apply List.reverse_inj.mp
      rw [← List.map_reverse]
      exact (Option.some.inj path).symm
    cases metric <;> cases eqx <;> cases eqy
    · simp [CanonicalBranchNode.depth,hist]
    · simp [CanonicalComparisonFrame.frameDistance,CanonicalComparisonFrame.pathDistance,
        hist,← List.map_reverse,common_map]
  case phantom => contradiction
  case ringDuplicate d =>
    obtain ⟨x,hx,eqx⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨y,hy,eqy⟩ := Option.bind_eq_some_iff.mp right
    have xh := (origin_valid hx).2.2
    have yh := (origin_valid hy).2.2
    have hist : y.history = x.history.map σ := by
      apply List.reverse_inj.mp
      rw [← List.map_reverse,xh,yh]
      simp [CanonicalComparisonFrame.duplicateRootwardCoordinate,List.map_tail,List.map_reverse,List.map_take]
    cases metric <;> cases eqx <;> cases eqy
    · simp [CanonicalBranchNode.depth,hist]
    · simp [CanonicalComparisonFrame.frameDistance,CanonicalComparisonFrame.pathDistance,
        hist,← List.map_reverse,common_map]

private theorem root_agrees {m σ} (raw : RawAutomorphism m σ) (sat : m.localizedMancudeEdges = [])
    (metric : Metric) (view other : CanonicalSourceTree) (focus : List Nat) (depth : Nat)
    (p : CanonicalBranchNode) {a b : CanonicalBranchKey}
    (left : m.canonicalRootKeyAuthoritativeWithRule1b? (distance? metric view focus depth) p true = some a)
    (right : m.canonicalRootKeyAuthoritativeWithRule1b? (distance? metric other (focus.map σ) depth)
      (mapNode σ p) true = some b) : a.rule1a = b.rule1a ∧ a.rule1b = b.rule1b ∧ a.rule2 = b.rule2 := by
  have z (i : Nat) : m.atomZAt (σ i) = m.atomZAt i := by simp [atomZAt,raw.atoms]
  have mass (i : Nat) : m.atomMassAt (σ i) = m.atomMassAt i := by simp [atomMassAt,atomMassAt?,raw.atoms]
  have lab : m.canonicalRule1aLabelAuthoritative? (mapNode σ p) = m.canonicalRule1aLabelAuthoritative? p := by
    cases h : p.provenance <;> simp [canonicalRule1aLabelAuthoritative?,mapNode,h,
      mancudeRule1aLabelAuthoritative?,sat,containsUndirectedEdge,z]
  unfold canonicalRootKeyAuthoritativeWithRule1b? at left right
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨u,hu,ex⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨v,hv,ey⟩ := Option.bind_eq_some_iff.mp rest
  rw [lab,hx] at hy
  cases hy
  have eq := distance_agrees σ metric view other focus depth p u v hu hv
  subst v
  cases ex; cases ey
  simp [mapNode,mass]

private theorem observables_perm {xs ys : List CanonicalRule3Key}
    (paired : Paired (fun x y => canonicalRule3Observable x = canonicalRule3Observable y) xs ys) :
    (xs.map canonicalRule3Observable).Perm (ys.map canonicalRule3Observable) := by
  obtain ⟨zs,aligned,perm⟩ := paired
  have equal : xs.map canonicalRule3Observable = zs.map canonicalRule3Observable := by
    clear perm
    induction aligned with
    | nil => rfl
    | cons h _ ih => exact congrArg₂ List.cons h ih
  exact equal ▸ perm.map _

/-- This is the constitutional component call in keysAt?, with all edge
stereo observations withheld. The back component is still supplied. -/
def key? (m : RawMolecule) (metric : Metric) (view : CanonicalSourceTree) (focus : List Nat)
    (fuel depth : Nat) (back t : CanonicalSourceTree) :=
  RingAlkeneAuxiliary.component? m (distance? metric view focus) (fun _ _ _ => some none)
    fuel depth back t none

private theorem component_agrees {m σ} (raw : RawAutomorphism m σ) (sat : m.localizedMancudeEdges = [])
    (metric : Metric) (view other : CanonicalSourceTree) (focus : List Nat) (fuel depth : Nat)
    (back back' t u : CanonicalSourceTree) (aligned : Aligned σ fuel t u)
    {a b} (left : key? m metric view focus fuel depth back t = some a)
    (right : key? m metric other (focus.map σ) fuel depth back' u = some b) :
    canonicalRule3Observable a = canonicalRule3Observable b := by
  induction fuel generalizing depth back back' t u a b with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨root,kids⟩ := aligned
    unfold key? RingAlkeneAuxiliary.component? at left right
    obtain ⟨xs,lx,rest⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨x,hx,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨ys,ry,rest⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨y,hy,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    rw [root] at hy
    obtain ⟨hz,hd,hm⟩ := root_agrees raw sat metric view other focus depth _ hx hy
    have childEq : Paired (fun a b => canonicalRule3Observable a = canonicalRule3Observable b) xs ys :=
      paired_read kids _ _ (fun v w hw a b ha hb => ih (depth+1)
        (RingAlkeneAuxiliary.cut t v (some back)) (RingAlkeneAuxiliary.cut u w (some back'))
        v w hw ha hb) lx ry
    have sorted := map_sortCanonicalRule3Keys_observable_eq_of_perm (observables_perm childEq)
    have same := congrArg CanonicalRule3ComparisonProjection.observable
      (canonicalRule3ComparisonProjection_assembleCanonicalRule3Key_eq x none sorted)
    refine same.trans ?_
    simp [canonicalRule3ComparisonProjection,canonicalRule3Observable,assembleCanonicalRule3Key,
      assembleCanonicalBranchKey,hz,hd,hm]

/-- For two generated downward components related by the physical atom
exchange, every successful comparison sees identical Rules 1a, 1b, 2 and 3
layers. Both distance conventions use their actual successful origin lookup;
neither the component keys nor the child ordering are assumed equal. -/
theorem generated_keys {m σ} (raw : RawAutomorphism m σ) (sat : m.localizedMancudeEdges = [])
    (metric : Metric) (view other : CanonicalSourceTree) (focus : List Nat) (gen fuel depth : Nat)
    (p : CanonicalBranchNode) {back back' t u a b}
    (lt : RingCoreCopies.occurrenceTree? m gen p = some t)
    (rt : RingCoreCopies.occurrenceTree? m gen (mapNode σ p) = some u)
    (left : key? m metric view focus fuel depth back t = some a)
    (right : key? m metric other (focus.map σ) fuel depth back' u = some b) :
    canonicalRule3Observable a = canonicalRule3Observable b :=
  component_agrees raw sat metric view other focus fuel depth back back' t u (generated raw gen fuel p lt rt) left right

private theorem lex_map {α β : Type} (f : α → β) (c : α → α → Ordering) (d : β → β → Ordering)
    (h : ∀ x y, d (f x) (f y) = c x y) (xs ys : List α) :
    List.compareLex d (xs.map f) (ys.map f) = List.compareLex c xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.map_cons,List.compareLex_cons_cons,h,ih]

private theorem atomic_layers (a b : List (List CanonicalAtomicEntry)) :
    compareSparseCanonicalLayers compareRule1aValue (mapCanonicalAtomicLayers a) (mapCanonicalAtomicLayers b) =
    compareSparseCanonicalLayers compareCIPAtomicLabel a b := by
  apply lex_map
  intro x y
  apply lex_map
  rintro ⟨p,z⟩ ⟨q,w⟩
  simp [canonicalAtomicEntryValue,compareSparseCanonicalEntry,Ordering.byKey,compareLex,
    compareCIPAtomicLabel_eq_compare_labelValue]

private theorem compare_row {a b : CanonicalRule3Key} (obs : canonicalRule3Observable a = canonicalRule3Observable b)
    (k : CanonicalBranchKey) : compareCanonicalBranchKeys a.constitutional k = compareCanonicalBranchKeys b.constitutional k := by
  have z := congrArg CanonicalRule3Observable.rule1a obs
  have d := congrArg CanonicalRule3Observable.rule1b obs
  have m := congrArg CanonicalRule3Observable.rule2 obs
  simp only [canonicalRule3Observable] at z d m
  simp only [compareCanonicalBranchKeys,compareLex,Ordering.byKey,← atomic_layers,z,d,m]

private theorem input_read {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (all : xs.mapM f = some ys) {x : α} (mem : x ∈ xs) : ∃ y ∈ ys, f x = some y :=
  LocalizedMarkedTerminalGaugeSwap.forall₂_mem_left (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ all) x mem

private theorem tree_root {m gen p t} (tree : RingCoreCopies.occurrenceTree? m gen p = some t) :
    RingAlkeneAuxiliary.source t = p := by
  cases gen with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at tree
    split at tree <;> cases tree
    rfl
  | succ d =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tree
    cases eq; rfl

private theorem child_tree {m gen p t} (tree : RingCoreCopies.occurrenceTree? m (gen+1) p = some t)
    {q} (child : q ∈ m.canonicalChildren p) :
    ∃ u ∈ RingAlkeneAuxiliary.children t, RingCoreCopies.occurrenceTree? m gen q = some u := by
  obtain ⟨cs,all,eq⟩ := Option.bind_eq_some_iff.mp tree
  cases eq
  simpa only [RingAlkeneAuxiliary.children,unpack] using input_read all child

private theorem side_key {m root path metric view c keys} (table : keysAt? m root path metric view c = some keys)
    {t} (mem : t ∈ c.sides) : ∃ k, ((RingAlkeneAuxiliary.source t).atom,k.constitutional) ∈ keys ∧
      key? m metric view (RingAlkeneAuxiliary.source c.tree).history (2*m.atomCount+3) 1 view t = some k := by
  unfold keysAt? at table
  obtain ⟨_,_,table⟩ := Option.bind_eq_some_iff.mp table
  obtain ⟨_,_,table⟩ := Option.bind_eq_some_iff.mp table
  obtain ⟨pair,hp,h⟩ := input_read table mem
  obtain ⟨k,found,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨k,hp,found⟩

private theorem ray_for {keys rs} (table : ranks? keys = some rs) {atom k} (mem : (atom,k) ∈ keys) :
    ∃ r ∈ rs, r.atom = atom ∧ r.priority =
      keys.countP (fun v => compareCanonicalBranchKeys k v.2 == .gt) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r,hr,hit⟩ := input_read table (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  obtain ⟨row,read,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  refine ⟨_,hr,rfl,?_⟩
  change row.count .gt = _
  have rel := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ read
  clear * - rel
  induction rel with
  | nil => rfl
  | cons head _ ih =>
    have cmp := compared_key head
    simp [List.count_cons,List.countP_cons,cmp,ih]

/-- In a successfully compiled rank table at a fixed physical occurrence,
every downward child and its image receive the same earlier-rule rank. The
incoming component may participate in all four win counts. -/
theorem ranked_exchange {m σ} (raw : RawAutomorphism m σ) (sat : m.localizedMancudeEdges = [])
    {gen root path metric view c keys rs p q}
    (tree : RingCoreCopies.occurrenceTree? m (gen+1) p = some c.tree)
    (fixed : mapNode σ p = p) (child : q ∈ m.canonicalChildren p)
    (table : keysAt? m root path metric view c = some keys) (ranks : ranks? keys = some rs) :
    ∃ a ∈ rs, ∃ b ∈ rs, a.atom = q.atom ∧ b.atom = σ q.atom ∧ a.priority = b.priority := by
  have paired := (child_membership_transport raw p q).mpr child
  rw [fixed] at paired
  obtain ⟨t,mt,lt⟩ := child_tree tree child
  obtain ⟨u,mu,rt⟩ := child_tree tree paired
  obtain ⟨k,mk,hk⟩ := side_key table (List.mem_append_right c.back.toList mt)
  obtain ⟨l,ml,hl⟩ := side_key table (List.mem_append_right c.back.toList mu)
  have fixhist : (RingAlkeneAuxiliary.source c.tree).history.map σ = (RingAlkeneAuxiliary.source c.tree).history := by
    rw [tree_root tree]
    exact congrArg CanonicalBranchNode.history fixed
  have obs := generated_keys raw sat metric view view _ gen _ 1 q lt rt hk (fixhist ▸ hl)
  obtain ⟨a,ha,ea,pa⟩ := ray_for ranks mk
  obtain ⟨b,hb,eb,pb⟩ := ray_for ranks ml
  rw [tree_root lt] at ea
  rw [tree_root rt] at eb
  exact ⟨a,ha,b,hb,ea,eb,pa.trans ((congrArg (fun f => keys.countP f)
    (funext (fun v => congrArg (· == Ordering.gt) (compare_row obs v.2)))).trans pb.symm)⟩

open private RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Expose the earlier-rule table used at a physical site, without asking
for spatial hands. The builder and location traversal are the production ones. -/
def rawRanks? (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) := do
  let view ← RingAlkeneAuxiliary.coreTree? m root []
  let c ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  ranks? (← keysAt? m root path metric view c)

/-- A successful root table needs no separate occurrence construction or
key-comparison witness. Its constitutional symmetry comes from raw records. -/
theorem root_ranks {m σ} (raw : RawAutomorphism m σ) (sat : m.localizedMancudeEdges = [])
    {root metric rs q} (fix : σ root = root) (child : q ∈ m.canonicalChildren (canonicalCenterRoot root))
    (table : rawRanks? m root [] metric = some rs) :
    ∃ a ∈ rs, ∃ b ∈ rs, a.atom = q.atom ∧ b.atom = σ q.atom ∧ a.priority = b.priority := by
  unfold rawRanks? at table
  obtain ⟨view,ht,rest⟩ := Option.bind_eq_some_iff.mp table
  obtain ⟨c,hc,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ks,hk,hr⟩ := Option.bind_eq_some_iff.mp rest
  cases hc
  unfold RingAlkeneAuxiliary.coreTree? at ht
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  exact ranked_exchange raw sat ht (by simp [mapNode,canonicalCenterRoot,fix]) child hk hr

/-- Real history obtained by following the written sequence of atom numbers. -/
def walk (p : CanonicalBranchNode) (path : List Nat) :=
  path.foldl (fun q a => ⟨a,q.atom,a::q.history,.realAtom⟩) p

private theorem followed {m : RawMolecule} (path : List Nat) (gen : Nat) (p : CanonicalBranchNode)
    (start dst : RingDonorCentroid.Cursor)
    (tree : RingCoreCopies.occurrenceTree? m gen p = some start.tree)
    (follow : RingTwoSidedDonors.follow? path start = some dst) :
    path.length ≤ gen ∧ RingCoreCopies.occurrenceTree? m (gen-path.length) (walk p path) = some dst.tree := by
  induction path generalizing gen p start with
  | nil => cases follow; exact ⟨by simp,by simpa [walk] using tree⟩
  | cons a path ih =>
    cases gen with
    | zero =>
      unfold RingCoreCopies.occurrenceTree? at tree
      split at tree <;> try contradiction
      have eq := Option.some.inj tree
      simp [RingTwoSidedDonors.follow?,← eq,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList] at follow
    | succ gen =>
      unfold RingTwoSidedDonors.follow? at follow
      split at follow <;> try contradiction
      rename_i u found
      have mem : u ∈ (RingAlkeneAuxiliary.children start.tree).filter
          (fun t => !(RingAlkeneAuxiliary.source t).forcedLeaf && (RingAlkeneAuxiliary.source t).atom == a) := by
        rw [found]; simp
      obtain ⟨member,test⟩ := List.mem_filter.mp mem
      have child : ∃ q ∈ m.canonicalChildren p, RingCoreCopies.occurrenceTree? m gen q = some u := by
        obtain ⟨cs,built,eq⟩ := Option.bind_eq_some_iff.mp tree
        have e := Option.some.inj eq
        rw [← e] at member
        simp only [RingAlkeneAuxiliary.children,unpack] at member
        exact RingRetainedUnitPass.forOutput built member
      obtain ⟨q,hq,hgen⟩ := child
      rw [tree_root hgen] at test
      obtain ⟨real,atom⟩ := Bool.and_eq_true_iff.mp test
      have prov : q.provenance = .realAtom := by
        cases h : q.provenance <;> simp_all [CanonicalBranchNode.forcedLeaf]
      have eq : q = ⟨a,p.atom,a::p.history,.realAtom⟩ := by
        have hx := beq_iff_eq.mp atom
        have hh := m.canonicalChildren_history p q hq
        have hp := m.canonicalChildren_parent_eq p q hq
        rw [hx] at hh
        cases q
        congr
      subst q
      obtain ⟨bound,built⟩ := ih gen _ (start.enter u) hgen follow
      exact ⟨by simp; omega,by simpa only [walk,List.foldl_cons,List.length_cons,
        Nat.succ_sub_succ_eq_sub] using built⟩

/-- An arbitrary located physical site may have a large incoming ray. If the
exchange fixes that site's complete occurrence, two exchanged outgoing arms
still tie in every successful production rank table. -/
theorem path_ranks {m σ} (raw : RawAutomorphism m σ) (sat : m.localizedMancudeEdges = [])
    {root metric path rs q} (enough : path.length < m.atomCount+2)
    (fix : mapNode σ (walk (canonicalCenterRoot root) path) = walk (canonicalCenterRoot root) path)
    (child : q ∈ m.canonicalChildren (walk (canonicalCenterRoot root) path))
    (table : rawRanks? m root path metric = some rs) :
    ∃ a ∈ rs, ∃ b ∈ rs, a.atom = q.atom ∧ b.atom = σ q.atom ∧ a.priority = b.priority := by
  unfold rawRanks? at table
  obtain ⟨view,ht,rest⟩ := Option.bind_eq_some_iff.mp table
  obtain ⟨c,hc,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ks,hk,hr⟩ := Option.bind_eq_some_iff.mp rest
  unfold RingAlkeneAuxiliary.coreTree? at ht
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  have here := (followed path (m.atomCount+2) (canonicalCenterRoot root) ⟨view,none⟩ c ht hc).2
  rw [show m.atomCount+2-path.length = (m.atomCount+1-path.length)+1 by omega] at here
  exact ranked_exchange raw sat here fix child hk hr

open LocalizedGenericMarkedRecalculation (GoodNode WellFormedBonds)

/-- Real children extend a simple history. Once its length would exceed
the entire atom inventory, only terminal duplicates can still occur. -/
private theorem tree_exists {m : RawMolecule} (well : WellFormedBonds m)
    (fuel : Nat) (p : CanonicalBranchNode)
    (good : p.forcedLeaf = false → GoodNode m p) (budget : m.atomCount < p.history.length+fuel) :
    ∃ t, RingCoreCopies.occurrenceTree? m fuel p = some t := by
  induction fuel generalizing p with
  | zero =>
    have leaf : p.forcedLeaf = true := by
      cases h : p.forcedLeaf with
      | true => rfl
      | false => have := (good h).length_le; omega
    exact ⟨.node p .nil,by simp [RingCoreCopies.occurrenceTree?,canonicalTerminal,leaf]⟩
  | succ k ih =>
    suffices all : ∃ cs, (m.canonicalChildren p).mapM (RingCoreCopies.occurrenceTree? m k) = some cs by
      obtain ⟨cs,ok⟩ := all
      exact ⟨.node p (.ofList cs),by simp [RingCoreCopies.occurrenceTree?,ok]⟩
    apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
    intro c mem
    have live : p.forcedLeaf = false := by
        cases hp : p.forcedLeaf with
        | false => rfl
        | true => simp [canonicalChildren,hp] at mem
    apply ih c (fun real => (good live).child well mem real)
    rw [m.canonicalChildren_history p c mem,List.length_cons]
    omega

/-- The exact occurrence builder called by the raw pipeline has sufficient
fuel for every in-range physical root of a molecule with in-range bond ends. -/
theorem root_tree_total {m : RawMolecule} (well : WellFormedBonds m) {root : Nat} (inRange : root < m.atomCount) :
    ∃ view, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some view :=
  tree_exists well _ _ (fun _ => ⟨by simp [canonicalCenterRoot],by simpa [canonicalCenterRoot] using inRange⟩)
    (by simp [canonicalCenterRoot]; omega)

private theorem follow_append (xs ys : List Nat) (c : RingDonorCentroid.Cursor) :
    RingTwoSidedDonors.follow? (xs ++ ys) c =
      (RingTwoSidedDonors.follow? xs c).bind (RingTwoSidedDonors.follow? ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,RingTwoSidedDonors.follow?]
    generalize ((RingAlkeneAuxiliary.children c.tree).filter fun u =>
      !(RingAlkeneAuxiliary.source u).forcedLeaf && (RingAlkeneAuxiliary.source u).atom == a) = kids
    cases kids with
    | nil => rfl
    | cons u us => cases us with
      | nil => exact ih (c.enter u)
      | cons => rfl

private theorem walk_data (p : CanonicalBranchNode) (xs : List Nat)
    (head : p.history.head? = some p.atom) (real : p.provenance = .realAtom) :
    (walk p xs).history.reverse = p.history.reverse ++ xs ∧
    (walk p xs).history.head? = some (walk p xs).atom ∧
    (walk p xs).provenance = .realAtom := by
  induction xs generalizing p with
  | nil => exact ⟨by simp [walk],head,real⟩
  | cons a xs ih =>
    simpa [walk,List.append_assoc] using
      ih (⟨a,p.atom,a::p.history,.realAtom⟩ : CanonicalBranchNode) rfl rfl

/-- Each closure immediately below a reached real parent resolves to the exact real
ancestor at its stored position on the original path. The origin lookup itself
needs no separate success hypothesis, even when the path visits several rings. -/
theorem reached_closure_origin {m : RawMolecule} {gen root view path parent n d}
    (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    (reached : RingTwoSidedDonors.follow? path ⟨view,none⟩ = some parent)
    (child : n ∈ m.canonicalChildren (RingAlkeneAuxiliary.source parent.tree))
    (tag : n.provenance = .ringDuplicate d) :
    origin? view n d = some (walk (canonicalCenterRoot root) (path.take d)) := by
  let p := walk (canonicalCenterRoot root) path
  have atParent : RingAlkeneAuxiliary.source parent.tree = p :=
    tree_root (followed path gen _ _ _ tree reached).2
  rw [atParent] at child
  obtain ⟨trace,head,_⟩ := walk_data (canonicalCenterRoot root) path rfl rfl
  change p.history.reverse = [root] ++ path at trace
  obtain ⟨mem,stored,_⟩ := m.canonicalChildren_ringDuplicate_data p n head child d tag
  obtain ⟨i,found,idx⟩ := canonicalHistoryDistance_eq_index_of_mem p n.atom mem
  have eq := stored.trans idx
  rw [← eq] at found
  have bound := firstNatIndex?_eq_some_imp_lt_length _ _ _ found
  have selected := firstNatIndex?_eq_some_imp_getElem? _ _ _ found
  have history := m.canonicalChildren_history p n child
  have address : CanonicalComparisonFrame.duplicateRootwardCoordinate n d = root :: path.take d := by
    simp [CanonicalComparisonFrame.duplicateRootwardCoordinate,history,trace]
  have pre := reached
  rw [← List.take_append_drop d path,follow_append] at pre
  obtain ⟨cursor,part,_⟩ := Option.bind_eq_some_iff.mp pre
  have atOrigin := tree_root (followed (path.take d) gen _ _ _ tree part).2
  obtain ⟨originTrace,originHead,originReal⟩ := walk_data (canonicalCenterRoot root) (path.take d) rfl rfl
  change (walk (canonicalCenterRoot root) (path.take d)).history.reverse = root :: path.take d at originTrace
  have last : (p.history.reverse.take (d+1)).getLast? = some n.atom := by
    simp [List.getLast?_take,selected]
  rw [trace] at last
  have sameAtom : (walk (canonicalCenterRoot root) (path.take d)).atom = n.atom := by
    rw [← List.getLast?_reverse,originTrace] at originHead
    exact Option.some.inj (originHead.symm.trans (by simpa using last))
  have inRange : d < n.history.tail.length := by simpa [history] using bound
  have reverseTrace := congrArg List.reverse originTrace
  simp only [List.reverse_reverse,List.reverse_cons] at reverseTrace
  have guardBound : d < n.history.length - 1 := by simpa using inRange
  simp [origin?,guardBound,address,part,atOrigin,sameAtom,reverseTrace,originReal]

/-- The two production distance readings of a generated closure. Construction
reads its stored index. Auxiliary comparison measures to the same prefix from
the supplied focus, including when the focus lies on a different branch. -/
theorem reached_closure_distances {m : RawMolecule} {gen root view path parent n d}
    (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    (reached : RingTwoSidedDonors.follow? path ⟨view,none⟩ = some parent)
    (child : n ∈ m.canonicalChildren (RingAlkeneAuxiliary.source parent.tree))
    (tag : n.provenance = .ringDuplicate d) (focus : List Nat) (depth : Nat) :
    distance? .construction view focus depth n = some d ∧
    distance? .auxiliary view focus depth n =
      some (CanonicalComparisonFrame.pathDistance focus.reverse (root :: path.take d)) := by
  have origin := reached_closure_origin tree reached child tag
  obtain ⟨construction,auxiliary⟩ := distance_pair tag origin focus depth
  have valid := (origin_valid origin).2.2
  obtain ⟨trace,_,_⟩ := walk_data (canonicalCenterRoot root) (path.take d) rfl rfl
  change (walk (canonicalCenterRoot root) (path.take d)).history.reverse = root :: path.take d at trace
  have range : d < n.history.tail.length := by
    unfold origin? at origin
    obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp origin
    by_contra h
    simp only [guard,h,ite_false] at test
    contradiction
  have lengthEq := congrArg List.length valid
  simp only [CanonicalComparisonFrame.duplicateRootwardCoordinate,List.length_reverse,
    List.length_take,Nat.min_eq_left range] at lengthEq
  constructor
  · simpa [CanonicalBranchNode.depth,lengthEq] using construction
  · simpa only [CanonicalComparisonFrame.frameDistance,trace] using auxiliary

end TetraStereo.Engine.RingRawForkExchange
assert_kernel_only TetraStereo.Engine.RingRawForkExchange.generated_keys

assert_kernel_only TetraStereo.Engine.RingRawForkExchange.ranked_exchange
assert_kernel_only TetraStereo.Engine.RingRawForkExchange.root_ranks
assert_kernel_only TetraStereo.Engine.RingRawForkExchange.path_ranks
assert_kernel_only TetraStereo.Engine.RingRawForkExchange.root_tree_total
assert_kernel_only TetraStereo.Engine.RingRawForkExchange.reached_closure_origin
assert_kernel_only TetraStereo.Engine.RingRawForkExchange.reached_closure_distances
