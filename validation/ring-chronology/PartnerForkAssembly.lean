import TetraStereo.Engine.RingOccurrenceTreeAgreement

/-! Local sibling positions for the shared-donor haloalkyl family. These
statements use the complete key sorter used in the donor component reader. -/
namespace PartnerForkAssembly
open TetraStereo.OneCenter RawMolecule
abbrev Key := CanonicalRule3Key
abbrev Layer := List CanonicalAtomicEntry
abbrev layers (k : Key) := k.constitutional.rule1a

def rootRow (z : Nat) : Layer := [([],⟨z,1⟩)]

private theorem compare_of_atomic (a b : Key) (o : Ordering) (strict : o ≠ .eq)
    (h : compareSparseCanonicalLayers compareRule1aValue
      (mapCanonicalAtomicLayers (layers a)) (mapCanonicalAtomicLayers (layers b)) = o) :
    compareCanonicalRule3Keys a b = o := by
  cases o <;> simp_all [compareCanonicalRule3Keys,canonicalRule3Observable,
    compareCanonicalRule3Observable,compareConstitutionalObservable,Ordering.byKey,compareLex,layers]

private theorem root_gt (a b : Key) (x y : Nat) (ha : layers a = rootRow x :: ta)
    (hb : layers b = rootRow y :: tb) (high : y < x) : compareCanonicalRule3Keys a b = .gt := by
  apply compare_of_atomic _ _ _ (by decide)
  rw [ha,hb]
  have val : compareRule1aValue (canonicalLabelValue ⟨x,1⟩) (canonicalLabelValue ⟨y,1⟩) = .gt := by
    rw [← compareCIPAtomicLabel_eq_compare_labelValue]
    simpa [compareCIPAtomicLabel,CIPAtomicLabel.effectiveDenominator] using (compare_gt_iff_gt.mpr high)
  simp [mapCanonicalAtomicLayers,mapCanonicalAtomicLayer,rootRow,canonicalAtomicEntryValue,
    compareSparseCanonicalLayers,compareSparseCanonicalLayer,compareSparseCanonicalEntry,compareLex,
    Ordering.byKey,flip,compareCanonicalPath,List.compareLex,val]

private theorem longer (a b : Key) (z : Nat) (ha : layers a = rootRow z :: row :: tail)
    (hb : layers b = [rootRow z]) : compareCanonicalRule3Keys a b = .gt := by
  apply compare_of_atomic _ _ _ (by decide)
  rw [ha,hb]
  simp [mapCanonicalAtomicLayers,mapCanonicalAtomicLayer,rootRow,canonicalAtomicEntryValue,
    compareSparseCanonicalLayers,compareSparseCanonicalLayer,compareSparseCanonicalEntry,compareLex,
    Ordering.byKey,flip,compareCanonicalPath,List.compareLex,compareRule1aValue,compareOfLessAndEq]

private theorem reverse_lt {a b : Key} (h : compareCanonicalRule3Keys a b = .gt) :
    compareCanonicalRule3Keys b a = .lt := by
  haveI := compareCanonicalRule3Keys_transCmp
  rw [Std.OrientedCmp.eq_swap (cmp := compareCanonicalRule3Keys) (a := b) (b := a), h]
  rfl

private theorem sort_three (a b c : Key) (ab : compareCanonicalRule3Keys a b = .gt)
    (ac : compareCanonicalRule3Keys a c = .gt) (bc : compareCanonicalRule3Keys b c = .gt)
    (xs : List Key) (p : xs.Perm [a,b,c]) : sortCanonicalRule3Keys xs = [a,b,c] := by
  have h := List.mem_permutations'.2 p
  change xs ∈ [[a,b,c],[b,a,c],[b,c,a],[a,c,b],[c,a,b],[c,b,a]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h <;> subst xs <;>
    simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,ab,ac,bc,reverse_lt ab,reverse_lt ac,reverse_lt bc]

/-- At the far alkene carbon the ether is first, the growing carbon is
second, and a retained terminal carbon duplicate is third. -/
theorem far_fork (o c d : Key) (ho : layers o = rootRow 8 :: ot)
    (hc : layers c = rootRow 6 :: (e :: row) :: ct) (hd : layers d = [rootRow 6])
    (xs : List Key) (p : xs.Perm [o,c,d]) : sortCanonicalRule3Keys xs = [o,c,d] :=
  sort_three _ _ _ (root_gt _ _ _ _ ho hc (by decide))
    (root_gt _ _ _ _ ho hd (by decide)) (longer _ _ _ hc hd) xs p

theorem far_fork_counted_once (o c : Key) (ho : layers o = rootRow 8 :: ot)
    (hc : layers c = rootRow 6 :: ct) (xs : List Key) (p : xs.Perm [o,c]) :
    sortCanonicalRule3Keys xs = [o,c] := by
  have oc := root_gt _ _ _ _ ho hc (by decide)
  have h := List.mem_permutations'.2 p
  change xs ∈ [[o,c],[c,o]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h <;> subst xs <;>
    simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,oc,reverse_lt oc]


/-- Hydrogen keys may differ in their later rules or source identities.
Their relative order is invisible in the Rule 1a projection. -/
private theorem spacer_children (a h k : Key) (z : Nat) (hz : 1 < z)
    (ha : layers a = rootRow z :: tail) (hh : layers h = [rootRow 1])
    (hk : layers k = [rootRow 1]) (xs : List Key) (p : xs.Perm [a,h,k]) :
    (sortCanonicalRule3Keys xs).map layers = [layers a,[rootRow 1],[rootRow 1]] := by
  have ah := root_gt _ _ _ _ ha hh hz
  have ak := root_gt _ _ _ _ ha hk hz
  have mem := List.mem_permutations'.2 p
  change xs ∈ [[a,h,k],[h,a,k],[h,k,a],[a,k,h],[k,a,h],[k,h,a]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases hkcmp : compareCanonicalRule3Keys h k <;> cases khcmp : compareCanonicalRule3Keys k h <;>
    simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,ah,ak,reverse_lt ah,reverse_lt ak,
      hkcmp,khcmp,List.map_cons,List.map_nil,hh,hk]

def spacerRows (first : Layer) (rest : List Layer) : List Layer :=
  rootRow 6 :: (prefixCanonicalAtomicLayer 0 first ++ [([1],⟨1,1⟩),([2],⟨1,1⟩)]) ::
    rest.map (prefixCanonicalAtomicLayer 0)

private theorem merged_spacer (first : Layer) (rest : List Layer) :
    mergeAtomicObserved [first :: rest,[rootRow 1],[rootRow 1]] =
    (spacerRows first rest).tail := by
  unfold mergeAtomicObserved
  simp only [List.foldl_cons,List.foldl_nil,List.length_cons,List.length_nil,Nat.zero_add,
    Nat.zero_max,show max (rest.length+1) 1 = rest.length+1 by omega,List.zipIdx,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.ext_getElem
  · simp [spacerRows]
  · intro i hi hj
    cases i with
    | zero => simp [spacerRows,rootRow,prefixCanonicalAtomicLayer]
    | succ j =>
      have hj' : j < rest.length := by simpa [spacerRows] using hj
      simp [spacerRows,List.getD_eq_getElem?_getD,hj',prefixCanonicalAtomicLayer]

/-- The exact positional layers output by one call to the donor component's
sorter and assembler, with arbitrary source keys and incoming child order. -/
theorem assemble_spacer (r : CanonicalBranchKey) (obs : Option CanonicalRule3Observation)
    (a h k : Key) (z : Nat) (hz : 1 < z) (hr : r.rule1a = [rootRow 6])
    (ha : layers a = rootRow z :: tail) (hh : layers h = [rootRow 1])
    (hk : layers k = [rootRow 1]) (xs : List Key) (p : xs.Perm [a,h,k]) :
    layers (assembleCanonicalRule3Key r obs (sortCanonicalRule3Keys xs)) = spacerRows (rootRow z) tail := by
  change r.rule1a ++ mergeCanonicalAtomicChildren _ = _
  rw [hr,mergeCanonicalAtomicChildren_eq_observed,List.map_map]
  change [rootRow 6] ++ mergeAtomicObserved ((sortCanonicalRule3Keys xs).map layers) = _
  rw [spacer_children _ _ _ _ hz ha hh hk _ p,ha,merged_spacer]
  rfl


/-- Equal carbon roots are distinguished by their senior child at the next
sphere. Every other entry of that sphere and all later spheres may differ. -/
private theorem first_child_gt (a b : Key) (x y : Nat) (high : y < x)
    (ha : layers a = rootRow 6 :: (([0],⟨x,1⟩)::ra) :: ta)
    (hb : layers b = rootRow 6 :: (([0],⟨y,1⟩)::rb) :: tb) :
    compareCanonicalRule3Keys a b = .gt := by
  apply compare_of_atomic _ _ _ (by decide)
  rw [ha,hb]
  have val : compareRule1aValue (canonicalLabelValue ⟨x,1⟩) (canonicalLabelValue ⟨y,1⟩) = .gt := by
    rw [← compareCIPAtomicLabel_eq_compare_labelValue]
    simpa [compareCIPAtomicLabel,CIPAtomicLabel.effectiveDenominator] using (compare_gt_iff_gt.mpr high)
  simp [mapCanonicalAtomicLayers,mapCanonicalAtomicLayer,rootRow,canonicalAtomicEntryValue,
    compareSparseCanonicalLayers,compareSparseCanonicalLayer,compareSparseCanonicalEntry,compareLex,
    Ordering.byKey,flip,compareCanonicalPath,List.compareLex,val,
    (compareRule1aValue_eq_iff _ _).2 (rfl : canonicalLabelValue ⟨6,1⟩ = _)]

/-- Enter the opposite carbon in slot zero because its oxygen child beats
the senior carbon of the competing saturated arm. A terminal carbon copy,
when retained, is last. -/
theorem near_fork (q side dup : Key)
    (hq : layers q = rootRow 6 :: (([0],⟨8,1⟩)::rq) :: tq)
    (hs : layers side = rootRow 6 :: (([0],⟨6,1⟩)::rs) :: ts)
    (hd : layers dup = [rootRow 6]) (xs : List Key) (p : xs.Perm [q,side,dup]) :
    sortCanonicalRule3Keys xs = [q,side,dup] :=
  sort_three _ _ _ (first_child_gt _ _ _ _ (by decide) hq hs)
    (longer _ _ _ hq hd) (longer _ _ _ hs hd) xs p

theorem near_fork_counted_once (q side : Key)
    (hq : layers q = rootRow 6 :: (([0],⟨8,1⟩)::rq) :: tq)
    (hs : layers side = rootRow 6 :: (([0],⟨6,1⟩)::rs) :: ts)
    (xs : List Key) (p : xs.Perm [q,side]) : sortCanonicalRule3Keys xs = [q,side] := by
  have qs := first_child_gt _ _ _ _ (by decide) hq hs
  have h := List.mem_permutations'.2 p
  change xs ∈ [[q,side],[side,q]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h <;> subst xs <;>
    simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,qs,reverse_lt qs]


open TetraStereo.Engine RingAlkeneAuxiliary
open private source children remoteDistance component? cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private mapM_perm from TetraStereo.Engine.RingActivePairs

structure RealAt (m : RawMolecule) (t : CanonicalSourceTree) (z : Nat) : Prop where
  real : (source t).provenance = .realAtom
  element : m.atomZAt (source t).atom = z

structure LeafAt (m : RawMolecule) (t : CanonicalSourceTree) (z : Nat) : Prop extends RealAt m t z where
  terminal : children t = []

/-- An unordered explicit-hydrogen alkyl path in an occurrence tree.
The hypotheses describe real atoms and edges, with no priority data. -/
inductive AlkylPath (m : RawMolecule) (z : Nat) : Nat → CanonicalSourceTree → Prop
  | tip {t} : LeafAt m t z → AlkylPath m z 0 t
  | spacer {n t a h k} : RealAt m t 6 → (children t).Perm [a,h,k] →
      AlkylPath m z n a → LeafAt m h 1 → LeafAt m k 1 → AlkylPath m z (n+1) t

def headZ : Nat → Nat → Nat
  | 0,z => z
  | _+1,_ => 6

def below : Nat → Nat → List Layer
  | 0,_ => []
  | n+1,z => (spacerRows (rootRow (headZ n z)) (below n z)).tail

def profile (n z : Nat) := rootRow (headZ n z) :: below n z


/-- The first n spheres of an n-methylene arm are independent of the
terminal element. The next sphere starts with the terminal atom at address
0 repeated n times, followed by the same entries for every terminal atom. -/
theorem terminal_sphere (n : Nat) :
    ∃ (common : List Layer) (suffix : Layer), common.length = n ∧ ∀ z,
      profile n z = common ++ [(List.replicate n 0,⟨z,1⟩)::suffix] := by
  induction n with
  | zero => exact ⟨[],[],rfl,fun _ => rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨[rootRow 6],[([1],⟨1,1⟩),([2],⟨1,1⟩)],rfl,fun _ => rfl⟩
    | succ n =>
      obtain ⟨common,suffix,len,rows⟩ := ih
      cases common with
      | nil => simp at len
      | cons b bs =>
        let hrow : Layer := [([1],⟨1,1⟩),([2],⟨1,1⟩)]
        refine ⟨rootRow 6 :: (prefixCanonicalAtomicLayer 0 b ++ hrow) ::
          bs.map (prefixCanonicalAtomicLayer 0),prefixCanonicalAtomicLayer 0 suffix,by simp_all,?_⟩
        intro z
        have eqn := List.cons.inj (rows z)
        change spacerRows (rootRow (headZ (n+1) z)) (below (n+1) z) = _
        rw [eqn.1,eqn.2]
        simp [spacerRows,hrow,prefixCanonicalAtomicLayer,List.replicate_succ]


private theorem atomic_row_self (r : List (List Nat × ℚ)) :
    compareSparseCanonicalLayer compareRule1aValue r r = .eq := by
  induction r with
  | nil => rfl
  | cons entry rs ih =>
    obtain ⟨path,q⟩ := entry
    unfold compareSparseCanonicalLayer at ih ⊢
    simp only [List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,
      (compareRule1aValue_eq_iff q q).2 rfl,ih,Ordering.then]

/-- Complete donor keys for two matched methylene arms are ordered by
their terminal elements. All non-Rule-1a fields may vary independently. -/
theorem terminal_priority {a b : Key} {n x y : Nat} (high : y < x)
    (ha : layers a = profile n x) (hb : layers b = profile n y) : compareCanonicalRule3Keys a b = .gt := by
  obtain ⟨common,suffix,_,rows⟩ := terminal_sphere n
  apply compare_of_atomic _ _ _ (by decide)
  rw [ha,hb,rows x,rows y]
  have val : compareRule1aValue (canonicalLabelValue ⟨x,1⟩) (canonicalLabelValue ⟨y,1⟩) = .gt := by
    rw [← compareCIPAtomicLabel_eq_compare_labelValue]
    simpa [compareCIPAtomicLabel,CIPAtomicLabel.effectiveDenominator] using (compare_gt_iff_gt.mpr high)
  let address := List.replicate n 0
  have base : compareSparseCanonicalLayer compareRule1aValue
      (mapCanonicalAtomicLayer ((address,⟨x,1⟩)::suffix))
      (mapCanonicalAtomicLayer ((address,⟨y,1⟩)::suffix)) = .gt := by
    simp only [mapCanonicalAtomicLayer,List.map_cons,canonicalAtomicEntryValue,compareSparseCanonicalLayer,
      List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,val,Ordering.then]
  dsimp only [address] at base
  have skip (p u v : List (List (List Nat × ℚ))) :
      List.compareLex (compareSparseCanonicalLayer compareRule1aValue) (p++u) (p++v) =
      List.compareLex (compareSparseCanonicalLayer compareRule1aValue) u v := by
    induction p with
    | nil => rfl
    | cons r rs ih => simp only [List.cons_append,List.compareLex_cons_cons,atomic_row_self,ih,Ordering.then]
  simp only [mapCanonicalAtomicLayers,List.map_append,List.map_cons,List.map_nil,
    compareSparseCanonicalLayers,skip,List.compareLex_cons_cons,base,Ordering.then]

private theorem realRoot {m t z} (a : RealAt m t z) (depth : Nat) :
    ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? (remoteDistance depth) (source t) true = some k ∧
      k.rule1a = [rootRow z] := by
  simp [canonicalRootKeyAuthoritativeWithRule1b?,canonicalRule1aLabelAuthoritative?,remoteDistance,
    CanonicalBranchNode.forcedLeaf,a.real,a.element,rootRow]

/-- The donor reader uses an empty Rule 3 observation when computing a
constitutional ray. The incoming cut may be anywhere in the full tree. -/
abbrev read (m : RawMolecule) (fuel depth : Nat) (back t : CanonicalSourceTree) :=
  component? m remoteDistance (fun _ _ _ => some none) fuel depth back t none

private theorem leaf_read {m t z} (a : LeafAt m t z) (fuel depth : Nat) (back : CanonicalSourceTree) :
    ∃ key, read m (fuel+1) depth back t = some key ∧ layers key = [rootRow z] := by
  obtain ⟨r,hr,hz⟩ := realRoot a.toRealAt depth
  simp [read,component?,a.terminal,hr,layers,assembleCanonicalRule3Key,assembleCanonicalBranchKey,
    sortCanonicalRule3Keys,mergeCanonicalAtomicChildren,canonicalChildLayerCount,hz]

/-- For every chain length, the actual recursive donor reader succeeds with
sufficient fuel and returns every Rule 1a layer and address exactly. -/
theorem alkyl_component {m t n z} (path : AlkylPath m z n t) (hz : 1 < z)
    (fuel depth : Nat) (enough : n < fuel) (back : CanonicalSourceTree) :
    ∃ key, read m fuel depth back t = some key ∧ layers key = profile n z := by
  induction path generalizing fuel depth back with
  | tip terminal =>
    cases fuel with
    | zero => omega
    | succ f => exact leaf_read terminal f depth back
  | @spacer n t a h k realT order _ leafH leafK ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨ar,arRead,arLayers⟩ := ih f (depth+1) (by omega) (cut t a (some back))
      obtain ⟨g,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
      obtain ⟨hk,hRead,hLayers⟩ := leaf_read leafH g (depth+1) (cut t h (some back))
      obtain ⟨kk,kRead,kLayers⟩ := leaf_read leafK g (depth+1) (cut t k (some back))
      let visit := fun child => read m (g+1) (depth+1) (cut t child (some back)) child
      have trio : [a,h,k].mapM visit = some [ar,hk,kk] := by
        simp [visit,List.mapM_cons,arRead,hRead,kRead]
      obtain ⟨keys,got,perm⟩ := mapM_perm order trio
      obtain ⟨r,root,rootZ⟩ := realRoot realT depth
      refine ⟨assembleCanonicalRule3Key r none (sortCanonicalRule3Keys keys),?_,?_⟩
      · change component? _ _ _ (_+1) _ _ _ _ = _
        rw [component?]
        simpa [visit,read] using
          (show ((children t).mapM visit >>= fun ks =>
            m.canonicalRootKeyAuthoritativeWithRule1b? (remoteDistance depth) (source t) true >>= fun rr =>
            some (assembleCanonicalRule3Key rr none (sortCanonicalRule3Keys ks))) = _ by
            simp [got,root])
      · have big : 1 < headZ n z := by cases n <;> simp_all [headZ]
        exact assemble_spacer _ _ _ _ _ _ big rootZ arLayers hLayers kLayers _ perm


/-- A local condition on the expansion of the written molecule. Node
histories participate in canonicalChildren, so a revisit does not qualify
as the next real methylene. No source tree or priority key is supplied. -/
structure RawLeaf (m : RawMolecule) (node : CanonicalBranchNode) (z : Nat) : Prop where
  real : node.provenance = .realAtom
  number : m.atomZAt node.atom = z
  ends : m.canonicalChildren node = []

inductive RawAlkylPath (m : RawMolecule) (z : Nat) : Nat → CanonicalBranchNode → Prop
  | tip {v} : RawLeaf m v z → RawAlkylPath m z 0 v
  | spacer {n v a h k} : v.provenance = .realAtom → m.atomZAt v.atom = 6 →
      (m.canonicalChildren v).Perm [a,h,k] → RawAlkylPath m z n a →
      RawLeaf m h 1 → RawLeaf m k 1 → RawAlkylPath m z (n+1) v

private theorem raw_leaf {m v z} (leaf : RawLeaf m v z) (fuel : Nat) :
    RingCoreCopies.occurrenceTree? m fuel v = some (.node v .nil) ∧ LeafAt m (.node v .nil) z := by
  constructor
  · cases fuel <;> simp [RingCoreCopies.occurrenceTree?,canonicalTerminal,leaf.ends,CanonicalSourceForest.ofList]
  · exact ⟨⟨leaf.real,leaf.number⟩,rfl⟩

/-- The raw occurrence builder realizes the chain with any child order and
any sufficient fuel. Counting stops exactly at the terminal atom. -/
theorem raw_occurrence {m z n v} (p : RawAlkylPath m z n v) (fuel : Nat) (enough : n ≤ fuel) :
    ∃ t, RingCoreCopies.occurrenceTree? m fuel v = some t ∧ AlkylPath m z n t := by
  induction p generalizing fuel with
  | tip leaf => exact ⟨_,(raw_leaf leaf fuel).1,.tip (raw_leaf leaf fuel).2⟩
  | @spacer n v a h k realV number order _ leafH leafK ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨arm,got,path⟩ := ih f (by omega)
      obtain ⟨hr,hp⟩ := raw_leaf leafH f
      obtain ⟨kr,kp⟩ := raw_leaf leafK f
      have trio : [a,h,k].mapM (RingCoreCopies.occurrenceTree? m f) =
          some [arm,.node h .nil,.node k .nil] := by simp [List.mapM_cons,got,hr,kr]
      obtain ⟨cs,hcs,perm⟩ := mapM_perm order trio
      refine ⟨.node v (.ofList cs),by simp [RingCoreCopies.occurrenceTree?,hcs],?_⟩
      apply AlkylPath.spacer (t := .node v (.ofList cs)) ⟨realV,number⟩ _ path hp kp
      simpa [children] using perm

theorem raw_component {m z n v} (p : RawAlkylPath m z n v) (hz : 1 < z)
    (treeFuel readFuel depth : Nat) (treeEnough : n ≤ treeFuel) (readEnough : n < readFuel)
    (back : CanonicalSourceTree) :
    ∃ t k, RingCoreCopies.occurrenceTree? m treeFuel v = some t ∧
      read m readFuel depth back t = some k ∧ layers k = profile n z := by
  obtain ⟨t,ht,chain⟩ := raw_occurrence p treeFuel treeEnough
  obtain ⟨k,hk,rows⟩ := alkyl_component chain hz readFuel depth readEnough back
  exact ⟨t,k,ht,hk,rows⟩


def leafOK (m : RawMolecule) (v : CanonicalBranchNode) (z : Nat) : Bool :=
  v.provenance == .realAtom && m.atomZAt v.atom == z && (m.canonicalChildren v).isEmpty

private theorem leafOK_iff {m v z} : leafOK m v z = true ↔ RawLeaf m v z := by
  simp only [leafOK,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff]
  exact ⟨fun ⟨⟨r,e⟩,c⟩ => ⟨r,e,c⟩,fun l => ⟨⟨l.real,l.number⟩,l.ends⟩⟩

private def continuing? (m : RawMolecule) : List CanonicalBranchNode → Option CanonicalBranchNode
  | [a,h,k] => if leafOK m h 1 && leafOK m k 1 then some a else none
  | _ => none

/-- Decide the raw path condition directly on the input graph. The arity
test bounds the local permutation search to six orders. Removing duplicate
candidates avoids retracing the entire arm when the hydrogens exchange. -/
def pathOK (m : RawMolecule) (z : Nat) : Nat → CanonicalBranchNode → Bool
  | 0,v => leafOK m v z
  | n+1,v =>
    let kids := m.canonicalChildren v
    v.provenance == .realAtom && m.atomZAt v.atom == 6 && kids.length == 3 &&
      (kids.permutations'.filterMap (continuing? m)).dedup.any (pathOK m z n)

theorem pathOK_iff {m z n v} : pathOK m z n v = true ↔ RawAlkylPath m z n v := by
  induction n generalizing v with
  | zero =>
    exact ⟨fun h => .tip (leafOK_iff.mp h),fun h => by cases h with | tip l => exact leafOK_iff.mpr l⟩
  | succ n ih =>
    simp only [pathOK,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_dedup,
      List.mem_filterMap,List.mem_permutations']
    constructor
    · rintro ⟨⟨⟨realV,number⟩,_⟩,v',⟨xs,perm,hit⟩,rest⟩
      unfold continuing? at hit
      split at hit
      · rename_i a h k
        split at hit
        · rename_i ok
          obtain rfl := Option.some.inj hit
          obtain ⟨hh,hk⟩ := Bool.and_eq_true_iff.mp ok
          exact .spacer realV number perm.symm (ih.mp rest) (leafOK_iff.mp hh) (leafOK_iff.mp hk)
        · contradiction
      · contradiction
    · intro chain
      cases chain with
      | spacer realV number perm rest leafH leafK =>
        exact ⟨⟨⟨realV,number⟩,perm.length_eq⟩,_,⟨_,perm.symm,by
          simp [continuing?,leafOK_iff.mpr leafH,leafOK_iff.mpr leafK]⟩,ih.mpr rest⟩

open RingOccurrenceTreeAgreement

/-- Read local path membership as an unordered recursive observation. -/
private def shape (m : RawMolecule) (v : CanonicalBranchNode)
    (cs : Multiset (Nat → Nat → Prop)) : Nat → Nat → Prop
  | 0,z => v.provenance = .realAtom ∧ m.atomZAt v.atom = z ∧ cs = 0
  | n+1,z => v.provenance = .realAtom ∧ m.atomZAt v.atom = 6 ∧
      ∃ a h k : Nat → Nat → Prop, cs = Multiset.ofList [a,h,k] ∧ a n z ∧ h 0 1 ∧ k 0 1

private theorem forest_values {α : Type} (f : CanonicalBranchNode → Multiset α → α)
    (cs : CanonicalSourceForest) : evaluateForest f cs = cs.toList.map (evaluate f) := by
  induction cs using CanonicalSourceForest.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (_ :: ·) ih

private theorem eval_shape (m : RawMolecule) (t : CanonicalSourceTree) :
    evaluate (shape m) t = shape m (source t) ((children t).map (evaluate (shape m)) : List _) := by
  cases t with | node _ cs => simp [evaluate,source,children,forest_values]

private theorem at_leaf (m : RawMolecule) (t : CanonicalSourceTree) (z : Nat) :
    evaluate (shape m) t 0 z ↔ LeafAt m t z := by
  rw [eval_shape]
  simp only [shape,Multiset.coe_eq_zero,List.map_eq_nil_iff]
  exact ⟨fun ⟨r,e,h⟩ => ⟨⟨r,e⟩,h⟩,fun l => ⟨l.real,l.element,l.terminal⟩⟩

private theorem unmap_three {α β : Type} (f : α → β) (xs : List α) {a b c : β}
    (p : (xs.map f).Perm [a,b,c]) :
    ∃ i j k, xs.Perm [i,j,k] ∧ f i = a ∧ f j = b ∧ f k = c := by
  have factor : Relation.Comp (· = List.map f ·) List.Perm [a,b,c] xs := by
    rw [List.eq_map_comp_perm]
    exact p.symm
  obtain ⟨ys,eq,order⟩ := factor
  have len : ys.length = 3 := by simpa using (congrArg List.length eq).symm
  match ys with
  | [i,j,k] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
    exact ⟨i,j,k,order.symm,eq.1.symm,eq.2.1.symm,eq.2.2.symm⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

private theorem shape_iff {m n t z} : evaluate (shape m) t n z ↔ AlkylPath m z n t := by
  induction n generalizing t with
  | zero =>
    exact ⟨fun h => .tip ((at_leaf ..).mp h),fun h => by cases h with | tip l => exact (at_leaf ..).mpr l⟩
  | succ n ih =>
    rw [eval_shape]
    simp only [shape]
    constructor
    · rintro ⟨r,e,a,h,k,cs,chain,h₁,h₂⟩
      obtain ⟨a',h',k',perm,ea,eh,ek⟩ := unmap_three (evaluate (shape m)) (children t) (Multiset.coe_eq_coe.mp cs)
      exact .spacer ⟨r,e⟩ perm (ih.mp (by simpa only [ea] using chain : evaluate (shape m) a' n z))
        ((at_leaf ..).mp (by rw [eh]; exact h₁)) ((at_leaf ..).mp (by rw [ek]; exact h₂))
    · intro p
      cases p with
      | @spacer _ _ a h k root ord chain h₁ h₂ =>
        exact ⟨root.real,root.element,_,_,_,Quot.sound (ord.map (evaluate (shape m))),
          ih.mpr chain,(at_leaf ..).mpr h₁,(at_leaf ..).mpr h₂⟩

/-- An authoritative source tree may reorder every sibling list. The raw
graph certificate still determines the complete donor ray on that tree,
for any successful Rule 1b observer in the source builder. -/
theorem authoritative_component {m z n v} (p : RawAlkylPath m z n v) (hz : 1 < z)
    (obs : CanonicalBranchNode → Option Nat) (treeFuel readFuel depth : Nat)
    (treeEnough : n ≤ treeFuel) (readEnough : n < readFuel) (back : CanonicalSourceTree)
    (key : CanonicalBranchKey) (built : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs treeFuel v = some key) :
    ∃ t k, key.sourceTree? = some t ∧ read m readFuel depth back t = some k ∧ layers k = profile n z := by
  obtain ⟨direct,got,arm⟩ := raw_occurrence p treeFuel treeEnough
  obtain ⟨src,hs,same⟩ := source_tree_agreement _ _ _ _ _ _ built got
  have hasPath : evaluate (shape m) src n z := by rw [same (shape m)]; exact shape_iff.mpr arm
  obtain ⟨k,hk,rows⟩ := alkyl_component (shape_iff.mp hasPath) hz readFuel depth readEnough back
  exact ⟨src,k,hs,hk,rows⟩


/-- Two checked raw molecular paths of equal methylene count sort by their
terminal elements after authoritative compilation and donor rerooting. -/
theorem checked_priority {m n x y a b} (left : pathOK m x n a = true)
    (right : pathOK m y n b = true) (heavy : 1 < y) (high : y < x)
    (obs : CanonicalBranchNode → Option Nat) (buildFuel readFuel depth : Nat)
    (buildEnough : n ≤ buildFuel) (readEnough : n < readFuel)
    (backA backB : CanonicalSourceTree) (ka kb : CanonicalBranchKey)
    (builtA : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs buildFuel a = some ka)
    (builtB : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs buildFuel b = some kb) :
    ∃ ta tb ca cb, ka.sourceTree? = some ta ∧ kb.sourceTree? = some tb ∧
      read m readFuel depth backA ta = some ca ∧ read m readFuel depth backB tb = some cb ∧
      compareCanonicalRule3Keys ca cb = .gt := by
  obtain ⟨ta,ca,hA,rA,zA⟩ := authoritative_component (pathOK_iff.mp left) (by omega)
    obs buildFuel readFuel depth buildEnough readEnough backA ka builtA
  obtain ⟨tb,cb,hB,rB,zB⟩ := authoritative_component (pathOK_iff.mp right) heavy
    obs buildFuel readFuel depth buildEnough readEnough backB kb builtB
  exact ⟨ta,tb,ca,cb,hA,hB,rA,rB,terminal_priority high zA zB⟩

namespace Replay
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary

private def element : Nat → Option Element
  | 1 => some .H | 6 => some .C | 8 => some .O | 9 => some .F
  | 17 => some .Cl | 35 => some .Br | _ => none

private def input (rows : List String) : Option RawMolecule := do
  let mut atoms := #[]
  let mut bonds := #[]
  for row in rows do
    match row.splitOn " " with
    | ["A",z,charge,_,_,_] =>
      let e ← element (← z.toNat?)
      atoms := atoms.push { AtomSpec.aliphatic e with charge := ← charge.toInt?, explicitHydrogens? := some 0 }
    | ["B",a,b,order] =>
      let kind ← match order with
        | "1" => some ParsedBondKind.single | "2" => some .double | _ => none
      bonds := bonds.push ⟨← a.toNat?,← b.toNat?,kind⟩
    | "T" :: _ | "D" :: _ | [""] => pure ()
    | _ => none
  return {atoms := atoms.toList, bonds := bonds.toList}

private def rawNext (m : RawMolecule) (v : CanonicalBranchNode) (id : Nat) :=
  (m.canonicalChildren v).find? fun c => c.atom == id && !c.forcedLeaf

private def treeNext (v : CanonicalSourceTree) (id : Nat) :=
  (children v).find? fun c => (source c).atom == id && !(source c).forcedLeaf

private def checkArm (m : RawMolecule) (root : CanonicalSourceTree) (route : List Nat) (n z : Nat) : Bool := Id.run do
  let some v := route.foldlM (rawNext m) (canonicalCenterRoot 0) | return false
  let some t := route.foldlM treeNext root | return false
  let some k := read m (n+1) route.length root t | return false
  return decide (source t = v) && pathOK m z n v && !(pathOK m z (n+1) v) && !(pathOK m (z+1) n v) &&
    layers k == profile n z

private def runCase (block : String) : IO String := do
  let header :: rows := block.splitOn "\n" | throw (IO.userError "no case")
  let name :: _ := header.splitOn " " | throw (IO.userError "no name")
  let [kind,index,marker] := name.splitOn "-" | throw (IO.userError name)
  let some n := index.toNat? | throw (IO.userError name)
  let some m := input rows | throw (IO.userError s!"invalid graph in {name}")
  unless ["diene","dication"].contains kind && ["F","Br"].contains marker &&
      m.atomCount == 85+24*n do throw (IO.userError s!"unexpected case {name}")
  let some tree := comparisonRoot? m 0 | throw (IO.userError s!"no authoritative source tree in {name}")
  let l := n+4
  let start := 7+4*l
  let target := if marker == "F" then 9 else 35
  let other := if marker == "F" then 35 else 9
  let routes := [([1],start,target,other)] ++ [5,5+l].map fun a =>
    (List.range' a l ++ [2] ++ List.range' (5+2*l) l ++ [3,4],start+2*n+6,17,17)
  for (route,s,x,y) in routes do
    unless checkArm m tree (route++[s]) (n+1) x &&
        checkArm m tree (route++[s+n+2,s+n+3]) (n+2) y do
      throw (IO.userError s!"failed raw path or compiled subtree in {name} via {route}")
  return name

def run (file : System.FilePath) : IO Unit := do
  let blocks := (← IO.FS.readFile file).splitOn "CASE "
  let names ← blocks.tail.mapM runCase
  let wanted := [0,1,2,3,5,8].flatMap fun n => ["diene","dication"].flatMap fun kind =>
    ["F","Br"].map fun marker => s!"{kind}-{n}-{marker}"
  unless decide (names.Perm wanted) do throw (IO.userError "incomplete molecular panel")
  IO.println s!"{names.length} graphs, {6*names.length} raw path certificates and authoritative subtree profiles"

end Replay

end PartnerForkAssembly
assert_kernel_only PartnerForkAssembly.far_fork
assert_kernel_only PartnerForkAssembly.far_fork_counted_once
assert_kernel_only PartnerForkAssembly.terminal_priority
assert_kernel_only PartnerForkAssembly.terminal_sphere
assert_kernel_only PartnerForkAssembly.assemble_spacer
assert_kernel_only PartnerForkAssembly.near_fork
assert_kernel_only PartnerForkAssembly.near_fork_counted_once
assert_kernel_only PartnerForkAssembly.alkyl_component
assert_kernel_only PartnerForkAssembly.raw_component
assert_kernel_only PartnerForkAssembly.pathOK_iff

assert_kernel_only PartnerForkAssembly.checked_priority
assert_kernel_only PartnerForkAssembly.authoritative_component

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the PartnerDepth case export")
  PartnerForkAssembly.Replay.run file
