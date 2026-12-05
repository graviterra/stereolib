import TetraStereo.Engine.RingCoreDirection

/-! Orient comparisons on one completed occurrence tree from a centroid.
The chemical root used to construct duplicates and their provenance stays
in each node record. Only the directions used to visit this tree change. -/
namespace TetraStereo.Engine.RingDonorCentroid
open OneCenter RawMolecule RingCoreDirection
open RawLocalizedActualConstructedKeyTransport
open private RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source
  RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.EdgeReader RingAlkeneAuxiliary.incidentAt?
  RingAlkeneAuxiliary.remoteDistance from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingActivePairs.origin from TetraStereo.Engine.RingActivePairSoundness
open private child_le ofList_mass toList_mass weight_tie from TetraStereo.Engine.RingCoreDirection

private abbrev children := RingAlkeneAuxiliary.children
private abbrev cut := RingAlkeneAuxiliary.cut

/-- A location in the already expanded tree, with its full incoming component. -/
structure Cursor where
  tree : CanonicalSourceTree
  back : Option CanonicalSourceTree

def Cursor.sides (c : Cursor) := c.back.toList ++ children c.tree

def Cursor.total (c : Cursor) := (c.back.toList.map nodes).sum + nodes c.tree

def Cursor.enter (c : Cursor) (u : CanonicalSourceTree) : Cursor :=
  ⟨u,some (cut c.tree u c.back)⟩

inductive Reach : Cursor → Cursor → Prop where
  | here : Reach c c
  | step (child : u ∈ children c.tree) (rest : Reach (c.enter u) dst) : Reach c dst

private theorem balance (c : Cursor) (mem : u ∈ children c.tree) :
    nodes (cut c.tree u c.back) + nodes u = c.total := by
  obtain ⟨⟨n,cs⟩,back⟩ := c
  change u ∈ cs.toList at mem
  have perm := ((List.perm_cons_erase mem).map nodes).sum_eq
  simp only [List.map_cons,List.sum_cons,toList_mass] at perm
  simp only [cut,RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children,Cursor.total,
    nodes,ofList_mass,List.map_append,List.sum_append]
  omega

private theorem child_lt (c : Cursor) (mem : u ∈ children c.tree) : nodes u < nodes c.tree := by
  obtain ⟨⟨n,cs⟩,back⟩ := c
  have le := child_le (cs := cs) mem
  simp only [nodes]
  omega

theorem Reach.total_eq (h : Reach c d) : c.total = d.total := by
  induction h with
  | here => rfl
  | step mem _ ih => rw [← ih,← balance _ mem]; simp [Cursor.total,Cursor.enter]

/-- Each incident component contains at most half the represented occurrences. -/
def Balanced (c : Cursor) := ∀ u ∈ c.sides, 2 * nodes u ≤ c.total

private def locate (c : Cursor) (backSmall : ∀ u ∈ c.back, 2 * nodes u ≤ c.total) :
    { d : Cursor // Reach c d ∧ Balanced d } :=
  match h : (children c.tree).find? (fun u => 2 * nodes u > c.total) with
  | none => ⟨c,.here,by
      intro u hu
      rcases List.mem_append.mp hu with prev | next
      · exact backSmall u (by simpa using prev)
      · have bound := List.find?_eq_none.mp h u next
        simpa using bound⟩
  | some u =>
    have mem := List.mem_of_find?_eq_some h
    have large : 2 * nodes u > c.total := of_decide_eq_true (List.find?_some (p := fun v => decide (2 * nodes v > c.total)) h)
    have eqn := balance c mem
    have nextSmall : ∀ b ∈ (c.enter u).back, 2 * nodes b ≤ (c.enter u).total := by
      intro b hb
      change b ∈ some (cut c.tree u c.back) at hb
      have same : cut c.tree u c.back = b := by simpa using hb
      subst b
      simp only [Cursor.enter,Cursor.total,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    let answer := locate (c.enter u) nextSmall
    ⟨answer.val,.step mem answer.property.1,answer.property.2⟩
termination_by nodes c.tree
decreasing_by exact child_lt c mem

/-- Find a reachable centroid starting at any construction root. -/
def centroid (t : CanonicalSourceTree) := locate ⟨t,none⟩ (by simp)

def Cursor.oriented (c : Cursor) : CanonicalSourceTree :=
  .node (RingAlkeneAuxiliary.source c.tree) (.ofList c.sides)

private theorem oriented_children (c : Cursor) : children c.oriented = c.sides := by
  simp [Cursor.oriented,children,RingAlkeneAuxiliary.children]

/-- One edge rotation of the full occurrence tree. The two directed
components are retained verbatim. Sibling order at the focus is immaterial.
The root records include parent, construction history and duplicate tag. -/
inductive Rotation : CanonicalSourceTree → CanonicalSourceTree → Prop where
  | edge {before after : CanonicalSourceTree} (left right : CanonicalSourceTree)
      (oldRoot : RingAlkeneAuxiliary.source before = RingAlkeneAuxiliary.source left)
      (newRoot : RingAlkeneAuxiliary.source after = RingAlkeneAuxiliary.source right)
      (oldRays : (children before).Perm (right :: children left))
      (newRays : (children after).Perm (left :: children right)) : Rotation before after

theorem Rotation.reverse (h : Rotation a b) : Rotation b a := by
  cases h with
  | edge left right l r x y => exact .edge right left r l y x

private theorem enter_rotation (c : Cursor) (mem : u ∈ children c.tree) :
    Rotation c.oriented (c.enter u).oriented := by
  apply Rotation.edge (before := c.oriented) (after := (c.enter u).oriented) (cut c.tree u c.back) u rfl rfl
  · have sh := (List.perm_cons_erase mem).append_left c.back.toList
    rw [oriented_children]
    change (c.back.toList ++ children c.tree).Perm (u :: children (cut c.tree u c.back))
    simp only [cut,RingAlkeneAuxiliary.cut,children,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList_ofList]
    exact sh.trans List.perm_middle
  · simp [oriented_children,Cursor.sides,Cursor.enter]

private theorem rotations (path : Reach c dst) :
    Relation.ReflTransGen Rotation c.oriented dst.oriented ∧
    Relation.ReflTransGen Rotation dst.oriented c.oriented := by
  induction path with
  | here => exact ⟨.refl,.refl⟩
  | step mem _ ih => exact ⟨ih.1.head (enter_rotation _ mem),ih.2.tail (enter_rotation _ mem).reverse⟩

private theorem restoreForest (cs : CanonicalSourceForest) : CanonicalSourceForest.ofList cs.toList = cs := by
  cases cs with
  | nil => rfl
  | cons h t => simp [CanonicalSourceForest.toList,CanonicalSourceForest.ofList,restoreForest t]
termination_by sizeOf cs

/-- Both roots reach exactly the same full occurrence trees by actual edge
rotations. This excludes any rebuilding or relocation of a ring duplicate. -/
theorem centroid_rotations_iff (view target : CanonicalSourceTree) :
    Relation.ReflTransGen Rotation (centroid view).val.oriented target ↔
    Relation.ReflTransGen Rotation view target := by
  have both := rotations (centroid view).property.1
  have original : (⟨view,none⟩ : Cursor).oriented = view := by
    cases view
    simp [Cursor.oriented,Cursor.sides,children,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.source,restoreForest]
  rw [original] at both
  exact ⟨both.1.trans,both.2.trans⟩

private theorem oriented_total (c : Cursor) : nodes c.oriented = c.total := by
  obtain ⟨⟨n,cs⟩,b⟩ := c
  simp [Cursor.oriented,Cursor.sides,Cursor.total,children,RingAlkeneAuxiliary.children,
    nodes,ofList_mass,toList_mass]
  omega

private theorem small_below (h : Reach c d) (back : c.back = some b) (small : nodes c.tree ≤ nodes b) :
    ∃ q, d.back = some q ∧ nodes d.tree ≤ nodes q := by
  induction h generalizing b with
  | here => exact ⟨b,back,small⟩
  | @step u dst c mem _ ih =>
    have eqn := balance c mem
    have lt := child_lt c mem
    simp only [Cursor.total,back,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eqn
    exact ih rfl (by change nodes u ≤ nodes (cut c.tree u c.back); rw [back]; omega)

/-- At every noncentral occurrence the component towards the centroid
contains strictly more nodes than each individual outward component. -/
theorem outward_smaller (t : CanonicalSourceTree) (arm : u ∈ (centroid t).val.sides)
    (walk : Reach ((⟨(centroid t).val.oriented,none⟩ : Cursor).enter u) dst) :
    ∃ back, dst.back = some back ∧ ∀ v ∈ children dst.tree, nodes v < nodes back := by
  let c := (centroid t).val
  have half := (centroid t).property.2 u arm
  change 2 * nodes u ≤ c.total at half
  have entry : u ∈ children c.oriented := by rwa [oriented_children]
  have eqn := balance (⟨c.oriented,none⟩ : Cursor) entry
  simp only [Cursor.total,Option.toList_none,List.map_nil,List.sum_nil,Nat.zero_add,oriented_total] at eqn
  change nodes (cut c.oriented u none) + nodes u = c.total at eqn
  obtain ⟨q,hq,big⟩ := small_below walk rfl (by change nodes u ≤ nodes (cut c.oriented u none); omega)
  exact ⟨q,hq,fun v hv => lt_of_lt_of_le (child_lt dst hv) big⟩

/-- Count the Rule 1a slots emitted by the production directed-component
compiler, independently of its edge observer and sorting of tied children. -/
theorem component_count (m : RawMolecule) (dist : Nat → CanonicalBranchNode → Option Nat)
    (edge : RingAlkeneAuxiliary.EdgeReader) (fuel depth : Nat) (back t : CanonicalSourceTree)
    (obs : Option CanonicalRule3Observation) (k : CanonicalRule3Key)
    (ok : RingAlkeneAuxiliary.component? m dist edge fuel depth back t obs = some k) :
    k.constitutional.nodeCount = nodes t := by
  induction fuel generalizing depth back t obs k with
  | zero => contradiction
  | succ d ih =>
    unfold RingAlkeneAuxiliary.component? at ok
    obtain ⟨ks,hks,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rk,hr,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    have root : rk.nodeCount = 1 := by
      unfold canonicalRootKeyAuthoritativeWithRule1b? at hr
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      rfl
    let count := fun (a : CanonicalRule3Key) => a.constitutional.nodeCount
    have mapped (xs : List CanonicalSourceTree) (ys : List CanonicalRule3Key)
        (hp : List.Forall₂ (fun (child : CanonicalSourceTree) key => (do
          let near := cut t child (some back)
          let value ← edge (RingAlkeneAuxiliary.source back).atom near child
          RingAlkeneAuxiliary.component? m dist edge d (depth+1) near child value) = some key) xs ys) :
        ys.map count = xs.map nodes := by
      induction hp with
      | nil => rfl
      | cons one _ tail =>
        obtain ⟨mark,_,read⟩ := Option.bind_eq_some_iff.mp one
        exact congrArg₂ List.cons (ih _ _ _ _ _ read) tail
    have rows := mapped _ _ (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ hks)
    have reorder := ((sortCanonicalRule3Keys_perm ks).map count).sum_eq
    obtain ⟨n,cs⟩ := t
    simp only [assembleCanonicalRule3Key,assembleCanonicalBranchKey_nodeCount,root,List.map_map]
    change 1 + ((sortCanonicalRule3Keys ks).map count).sum = 1 + forestNodes cs
    rw [reorder,rows]
    exact congrArg (1 + ·) (toList_mass cs)

private theorem tied_counts {a b : CanonicalBranchKey} (same : tied a b) : a.nodeCount = b.nodeCount := by
  rw [nodeCount_eq_sum,nodeCount_eq_sum]
  apply weight_tie _ _ _ _ _ same
  intro x y e
  simpa using weight_tie _ (fun _ => 1) (fun _ _ _ => rfl) x y e

/-- On the same expanded tree, all complete Rule 1a ties between the
actual compiled components point away from the chosen centroid. -/
theorem no_incoming_tie (t : CanonicalSourceTree) (arm : u ∈ (centroid t).val.sides)
    (walk : Reach ((⟨(centroid t).val.oriented,none⟩ : Cursor).enter u) dst)
    (m : RawMolecule) (dist : Nat → CanonicalBranchNode → Option Nat) (edge : RingAlkeneAuxiliary.EdgeReader)
    (fuel depth : Nat) (context : CanonicalSourceTree) (obs : Option CanonicalRule3Observation) :
    ∃ back, dst.back = some back ∧ ∀ v ∈ children dst.tree, ∀ a b,
      RingAlkeneAuxiliary.component? m dist edge fuel depth context back obs = some a →
      RingAlkeneAuxiliary.component? m dist edge fuel depth context v obs = some b →
      ¬ tied a.constitutional b.constitutional := by
  obtain ⟨back,h,lt⟩ := outward_smaller t arm walk
  refine ⟨back,h,?_⟩
  intro v hv a b ha hb tie
  have eqn := tied_counts tie
  rw [component_count _ _ _ _ _ _ _ _ _ ha,component_count _ _ _ _ _ _ _ _ _ hb] at eqn
  exact (lt v hv).ne eqn.symm

/-- Check an exterior arm in the original chemical rooting, for one
specified copy projection. Only the first cut needs to be counted. -/
def lightEntry (view : CanonicalSourceTree) (id : Nat) : Bool :=
  match (children view).filter (fun t => !(RingAlkeneAuxiliary.source t).forcedLeaf &&
      (RingAlkeneAuxiliary.source t).atom == id) with
  | [u] => 2 * nodes u ≤ nodes view
  | _ => false

/-- Constitutionally tied arms satisfy the half-tree bound as soon as
both complete readings refer to this same projection. The other arm
is specified by occurrence membership after the entered arm is removed. -/
theorem lightEntry_of_tied (m : RawMolecule) (view : CanonicalSourceTree) (id : Nat)
    (u v : CanonicalSourceTree)
    (selected : (children view).filter (fun z => !(RingAlkeneAuxiliary.source z).forcedLeaf &&
      (RingAlkeneAuxiliary.source z).atom == id) = [u])
    (other : v ∈ (children view).erase u)
    (dist : Nat → CanonicalBranchNode → Option Nat) (edge : RingAlkeneAuxiliary.EdgeReader)
    (fuel depth : Nat) (context : CanonicalSourceTree) (obs : Option CanonicalRule3Observation)
    (a b : CanonicalRule3Key)
    (first : RingAlkeneAuxiliary.component? m dist edge fuel depth context u obs = some a)
    (second : RingAlkeneAuxiliary.component? m dist edge fuel depth context v obs = some b)
    (same : tied a.constitutional b.constitutional) : lightEntry view id = true := by
  have listed := List.mem_filter.mp (selected ▸ List.mem_cons_self : u ∈ (children view).filter (fun z => !(RingAlkeneAuxiliary.source z).forcedLeaf && (RingAlkeneAuxiliary.source z).atom == id))
  have mem := listed.1
  have eqn := tied_counts same
  rw [component_count _ _ _ _ _ _ _ _ _ first,component_count _ _ _ _ _ _ _ _ _ second] at eqn
  have bal := balance (⟨view,none⟩ : Cursor) mem
  change nodes (cut view u none) + nodes u = 0 + nodes view at bal
  have member : v ∈ children (cut view u none) := by
    simpa [children,cut,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.cut] using other
  have bound := child_lt (⟨cut view u none,none⟩ : Cursor) member
  change nodes v < nodes (cut view u none) at bound
  simp only [lightEntry,selected,decide_eq_true_eq]
  omega

private theorem incident_sizes (path : List Nat) (c : Cursor) (b : CanonicalSourceTree)
    (hb : c.back = some b) (small : nodes c.tree ≤ nodes b)
    (ss : List CanonicalSourceTree) (ok : RingAlkeneAuxiliary.incidentAt? path c.back c.tree = some ss) :
    ∃ q tail, ss = q :: tail ∧ ∀ v ∈ tail, nodes v < nodes q := by
  induction path generalizing c b with
  | nil =>
    change some (c.back.toList ++ children c.tree) = some ss at ok
    rw [hb] at ok
    exact ⟨b,_,(Option.some.inj ok).symm,fun v mem => lt_of_lt_of_le (child_lt c mem) small⟩
  | cons a rest ih =>
    unfold RingAlkeneAuxiliary.incidentAt? at ok
    split at ok
    · rename_i u found
      have listed : u ∈ (children c.tree).filter (fun z => !(RingAlkeneAuxiliary.source z).forcedLeaf && (RingAlkeneAuxiliary.source z).atom == a) := by rw [found]; simp
      have mem := (List.mem_filter.mp listed).1
      have eqn := balance c mem
      have lt := child_lt c mem
      simp only [Cursor.total,hb,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eqn
      apply ih (c.enter u) _ rfl _ ok
      change nodes u ≤ nodes (cut c.tree u c.back)
      rw [hb]
      omega
    · contradiction

/-- On the chemical root's own tree, a successful production donor read at
any depth in a light arm always separates its incoming ray under Rule 1a.
Its outgoing rays can still tie with one another. -/
theorem donorRays_no_incoming_tie (m : RawMolecule) (root first : Nat) (path : List Nat)
    (view : CanonicalSourceTree) (light : lightEntry view first = true)
    (rays : List RingAlkeneAuxiliary.DonorRay)
    (read : RingAlkeneAuxiliary.donorRays? m root (first :: path) view = some rays) :
    ∃ incoming tail, rays = incoming :: tail ∧ ∀ v ∈ tail, ¬ tied incoming.key v.key := by
  unfold RingAlkeneAuxiliary.donorRays? at read
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨ss,hss,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rayRead⟩ := Option.bind_eq_some_iff.mp rest
  unfold RingAlkeneAuxiliary.incidentAt? at hss
  split at hss
  · rename_i u found
    have listed : u ∈ (children view).filter (fun z => !(RingAlkeneAuxiliary.source z).forcedLeaf && (RingAlkeneAuxiliary.source z).atom == first) := by rw [found]; simp
    have mem := (List.mem_filter.mp listed).1
    have half : 2 * nodes u ≤ nodes view := by simpa [lightEntry,children,found] using light
    have bal := balance (⟨view,none⟩ : Cursor) mem
    change nodes (cut view u none) + nodes u = 0 + nodes view at bal
    obtain ⟨q,tail,hq,big⟩ := incident_sizes path (⟨u,some (cut view u none)⟩ : Cursor) _ rfl
      (by change nodes u ≤ nodes (cut view u none); omega) ss hss
    subst ss
    have aligned := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ rayRead
    have counts : List.Forall₂ (fun t (r : RingAlkeneAuxiliary.DonorRay) => r.key.nodeCount = nodes t)
        (q :: tail) rays := by
      apply List.Forall₂.imp _ aligned
      intro side ray h
      obtain ⟨k,ok,out⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj out
      exact component_count _ _ _ _ _ _ _ _ _ ok
    cases counts with
    | cons firstCount alignedTail =>
      refine ⟨_,_,rfl,?_⟩
      intro v hv same
      obtain ⟨t,ht,readT⟩ := RingActivePairs.origin (rel := fun t (r : RingAlkeneAuxiliary.DonorRay) => r.key.nodeCount = nodes t) alignedTail hv
      have smaller := big t ht
      have eqn := tied_counts same
      exact smaller.ne ((readT.symm.trans eqn.symm).trans firstCount)
  · contradiction

end TetraStereo.Engine.RingDonorCentroid
assert_kernel_only TetraStereo.Engine.RingDonorCentroid.no_incoming_tie
assert_kernel_only TetraStereo.Engine.RingDonorCentroid.donorRays_no_incoming_tie
assert_kernel_only TetraStereo.Engine.RingDonorCentroid.lightEntry_of_tied
assert_kernel_only TetraStereo.Engine.RingDonorCentroid.centroid_rotations_iff
