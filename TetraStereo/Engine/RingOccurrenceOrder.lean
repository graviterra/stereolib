import TetraStereo.Engine.RingRotationInventory

/-! Recover the original molecular child order from a relocated occurrence
view using the graph's construction order and the retained node records. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingOccurrenceOrder
open OneCenter RawMolecule RingSourceTreeTransport RingRotationInventory RingDonorCentroid
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.exterior?
  RingAlkeneAuxiliary.saturatedArmKey? RingAlkeneAuxiliary.saturatedTreesIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private forest_related related_iff eval_canonical pack source_canonical from TetraStereo.Engine.RingSourceTreeTransport
open private restoreForest from TetraStereo.Engine.RingDonorCentroid
open private mapM_perm from TetraStereo.Engine.RingActivePairs

private abbrev Tree := CanonicalSourceTree
private abbrev Node := CanonicalBranchNode
private abbrev source := RingAlkeneAuxiliary.source
private abbrev kids := RingAlkeneAuxiliary.children

/-- A source record identifies a subtree only if every matching copy is
identical after recursively restoring its order. -/
private def unique (n : Node) (xs : List Tree) : Option Tree := do
  let y :: ys := xs.filter (fun t => source t == n) | none
  guard (ys.all (· == y))
  return y

private theorem unique_iff (n : Node) (xs : List Tree) (y : Tree) :
    unique n xs = some y ↔ y ∈ xs ∧ source y = n ∧ ∀ z ∈ xs, source z = n → z = y := by
  have member (z : Tree) : z ∈ xs.filter (fun t => source t == n) ↔ z ∈ xs ∧ source z = n := by simp
  unfold unique
  cases h : xs.filter (fun t => source t == n) with
  | nil =>
    simp only [h,List.not_mem_nil] at member
    exact ⟨by simp,fun ⟨hy,hn,_⟩ => False.elim ((member y).mpr ⟨hy,hn⟩)⟩
  | cons t ts =>
    rw [h] at member
    constructor
    · intro ok
      by_cases same : ts.all (· == t)
      · simp [same] at ok
        subst y
        obtain ⟨a,b⟩ := (member t).mp List.mem_cons_self
        exact ⟨a,b,fun z hz hn => (List.mem_cons.mp ((member z).mpr ⟨hz,hn⟩)).elim id
          (fun m => beq_iff_eq.mp (List.all_eq_true.mp same z m))⟩
      · simp [same,guard] at ok
    · rintro ⟨_,_,all⟩
      obtain ⟨a,b⟩ := (member t).mp List.mem_cons_self
      have eq := all _ a b
      subst y
      have same : ts.all (· == t) := List.all_eq_true.mpr (fun z hz => by
        obtain ⟨c,d⟩ := (member z).mp (List.mem_cons_of_mem _ hz)
        simpa using all z c d)
      simp [same]

private theorem unique_perm (n : Node) {xs ys : List Tree} (p : xs.Perm ys) : unique n xs = unique n ys := by
  apply Option.ext
  intro y
  simp only [unique_iff,p.mem_iff]

private def arrange? (m : RawMolecule) (n : Node) (xs : List Tree) : Option Tree := do
  let sorted := (m.canonicalChildren n).filterMap (fun k => unique k xs)
  guard (decide (xs.Perm sorted))
  return .node n (.ofList sorted)

private theorem arrange_perm (m : RawMolecule) (n : Node) {xs ys : List Tree} (p : xs.Perm ys) :
    arrange? m n xs = arrange? m n ys := by
  unfold arrange?
  simp only [unique_perm _ p,show ∀ zs, xs.Perm zs ↔ ys.Perm zs from fun _ => ⟨p.symm.trans,p.trans⟩]

/-- Restore the input bond-table order without assigning an order to a
donor by its atom number. The final multiplicity check also admits copy
projections that suppress some source records. -/
def restore? (m : RawMolecule) : Nat → Tree → Option Tree
  | 0,_ => none
  | d+1,t => do
    let cs ← (kids t).mapM (restore? m d)
    arrange? m (source t) cs

private theorem canonical_self (t : Tree) : Related t (canonical t) := (eval_canonical pack t).symm

theorem restore_related (m : RawMolecule) (fuel : Nat) {t u : Tree} (rel : Related t u) :
    restore? m fuel t = restore? m fuel u := by
  induction fuel generalizing t u with
  | zero => rfl
  | succ d ih =>
    obtain ⟨root,child⟩ := forest_related rel
    let visit := restore? m d
    have via (xs : List Tree) : xs.mapM visit = (xs.map canonical).mapM visit := by
      rw [List.mapM_map]
      exact congrArg (fun f => xs.mapM f) (funext (fun x => ih (canonical_self x)))
    simp only [restore?,root]
    change ((kids t).mapM visit).bind _ = ((kids u).mapM visit).bind _
    rw [via (kids t),via (kids u)]
    cases h : ((kids t).map canonical).mapM visit with
    | none =>
      cases j : ((kids u).map canonical).mapM visit with
      | none => rfl
      | some _ =>
        obtain ⟨_,bad,_⟩ := mapM_perm child j
        rw [h] at bad
        contradiction
    | some cs =>
      obtain ⟨ds,hd,order⟩ := mapM_perm child.symm h
      rw [hd]
      exact arrange_perm _ _ order.symm

private theorem arrange_exact (m : RawMolecule) (n : Node) (f : Node → Option Tree)
    (head : ∀ k ∈ m.canonicalChildren n, ∀ t, f k = some t → source t = k) :
    let cs := (m.canonicalChildren n).filterMap f
    arrange? m n cs = some (.node n (.ofList cs)) := by
  let ns := m.canonicalChildren n
  let cs := ns.filterMap f
  have lookup (k : Node) (hk : k ∈ ns) : unique k cs = f k := by
    apply Option.ext
    intro y
    simp only [unique_iff]
    constructor
    · rintro ⟨mem,src,_⟩
      obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp mem
      rwa [← src,head j hj y eq]
    · intro val
      refine ⟨List.mem_filterMap.mpr ⟨k,hk,val⟩,head _ hk _ val,?_⟩
      intro z member same
      obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp member
      rw [head j hj z eq] at same
      exact Option.some.inj (eq.symm.trans (same ▸ val))
  have sort : ns.filterMap (fun k => unique k cs) = cs := List.filterMap_congr lookup
  change (do guard (decide (cs.Perm (ns.filterMap (fun k => unique k cs))))
             return CanonicalSourceTree.node n (.ofList (ns.filterMap (fun k => unique k cs)))) = some (CanonicalSourceTree.node n (.ofList cs))
  rw [sort]
  simp

private theorem constructed_source (m : RawMolecule) (d : Nat) (n : Node) (t : Tree)
    (ok : RingCoreCopies.occurrenceTree? m d n = some t) : source t = n := by
  cases d <;> unfold RingCoreCopies.occurrenceTree? at ok
  · split at ok <;> cases ok
    rfl
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rfl

private def projected (inside once : Nat → Nat → Bool) (active : Bool) (t : Tree) :=
  if active then RingCoreCopies.project inside once t else t

private theorem projected_source (i s : Nat → Nat → Bool) (on : Bool) (t : Tree) :
    source (projected i s on t) = source t := by cases on <;> cases t <;> rfl

private def keep (inside once : Nat → Nat → Bool) (on : Bool) (p n : Node) : Option Bool :=
  if !on || !inside p.atom n.atom then some false else
  match n.provenance with
  | .multipleBondDuplicate _ =>
    if once p.atom n.atom && (n.atom == p.parent || !p.history.contains n.atom) then none else some false
  | .realAtom => some true
  | _ => some false

private def projectChild (i s : Nat → Nat → Bool) (on : Bool) (p : Node) (t : Tree) :=
  (keep i s on p (source t)).map (fun flag => projected i s flag t)

private theorem projected_children (i s : Nat → Nat → Bool) (on : Bool) (p : Node) (cs : CanonicalSourceForest) :
    kids (projected i s on (.node p cs)) = cs.toList.filterMap (projectChild i s on p) := by
  cases on with
  | false =>
    have id' : projectChild i s false p = some := funext (fun _ => rfl)
    simp [kids,RingAlkeneAuxiliary.children,id',projected]
  | true =>
    change (RingCoreCopies.projectForest i s p cs).toList = _
    cases cs with
    | nil => rfl
    | cons t tail =>
      have ih := projected_children i s true p tail
      change (RingCoreCopies.projectForest i s p tail).toList = _ at ih
      obtain ⟨n,ts⟩ := t
      cases within : i p.atom n.atom <;> cases tag : n.provenance <;>
        simp [RingCoreCopies.projectForest,within,tag,CanonicalSourceForest.toList,projectChild,keep,
          projected,source,RingAlkeneAuxiliary.source,ih,RingCoreCopies.project]
      split <;> rename_i test <;>
        simp [projectChild,keep,projected,source,RingAlkeneAuxiliary.source,within,tag,
          CanonicalSourceForest.toList,ih,test]
termination_by sizeOf cs

private theorem mapM_self {α : Type} (xs : List α) (f : α → Option α) (h : ∀ x ∈ xs, f x = some x) :
    xs.mapM f = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem filter_compiled {α β γ : Type} {xs : List α} {ys : List β}
    (f : α → Option β) (g : β → Option γ) (ok : xs.mapM f = some ys) :
    ys.filterMap g = xs.filterMap (fun k => (f k).bind g) := by
  have rel := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ ok
  clear ok
  induction rel with
  | nil => rfl
  | cons h _ ih => simp [List.filterMap_cons,h,ih]

/-- Every successful raw construction and every core-copy projection can
recover its original sibling order from the graph alone. Repeated equal
records and deleted copies require no unique-atom hypothesis. -/
theorem restore_projected (m : RawMolecule) (i s : Nat → Nat → Bool) (d : Nat)
    (n : Node) (t : Tree) (ok : RingCoreCopies.occurrenceTree? m d n = some t) (on : Bool) :
    restore? m (d+1) (projected i s on t) = some (projected i s on t) := by
  induction d generalizing n t on with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at ok
    split at ok <;> cases ok
    have empty : (m.canonicalChildren n).filterMap (fun _ => (none : Option Tree)) = [] :=
      List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
    cases on <;> simp [restore?,projected,RingCoreCopies.project,RingCoreCopies.projectForest,kids,
      RingAlkeneAuxiliary.children,CanonicalSourceForest.toList,arrange?,unique,empty,CanonicalSourceForest.ofList,
      source,RingAlkeneAuxiliary.source]
  | succ d ih =>
    unfold RingCoreCopies.occurrenceTree? at ok
    obtain ⟨cs,built,out⟩ := Option.bind_eq_some_iff.mp ok
    cases out
    let t : Tree := projected i s on (.node n (.ofList cs))
    let trim := projectChild i s on n
    let get := RingCoreCopies.occurrenceTree? m d
    have children : kids t = cs.filterMap trim := by
      simpa [t,trim] using projected_children i s on n (.ofList cs)
    have reapplied : (kids t).mapM (restore? m (d+1)) = some (kids t) := by
      apply mapM_self
      intro v hv
      rw [children] at hv
      obtain ⟨u,hu,hit⟩ := List.mem_filterMap.mp hv
      obtain ⟨k,_,found⟩ := RingRetainedUnitPass.forOutput built hu
      obtain ⟨mode,_,eq⟩ := Option.map_eq_some_iff.mp hit
      subst v
      exact ih k u found mode
    have spec := filter_compiled get trim built
    have head (k : Node) (_ : k ∈ m.canonicalChildren n) (v : Tree) (hit : (get k).bind trim = some v) :
        source v = k := by
      obtain ⟨u,found,kept⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨mode,_,eq⟩ := Option.map_eq_some_iff.mp kept
      subst v
      exact (projected_source i s mode u).trans (constructed_source _ _ _ _ found)
    have sort := arrange_exact m n (fun k => (get k).bind trim) head
    rw [← spec,← children] at sort
    have root : source t = n := projected_source i s on _
    change ((kids t).mapM (restore? m (d+1))).bind (arrange? m (source t)) = some t
    rw [reapplied,Option.bind_some,root,sort]
    cases on <;> simp [t,projected,RingCoreCopies.project,kids,RingAlkeneAuxiliary.children,restoreForest]

private inductive Increasing : Tree → Prop where
  | node {t : Tree} (depths : ∀ u ∈ kids t, (source t).history.length < (source u).history.length)
      (below : ∀ u ∈ kids t, Increasing u) : Increasing t

private theorem increasing_projected (m : RawMolecule) (i s : Nat → Nat → Bool) (d : Nat)
    (n : Node) (t : Tree) (ok : RingCoreCopies.occurrenceTree? m d n = some t) (on : Bool) :
    Increasing (projected i s on t) := by
  induction d generalizing n t on with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at ok
    split at ok <;> cases ok
    apply Increasing.node <;> cases on <;> simp [projected,RingCoreCopies.project,RingCoreCopies.projectForest,kids,
      RingAlkeneAuxiliary.children,CanonicalSourceForest.toList]
  | succ d ih =>
    unfold RingCoreCopies.occurrenceTree? at ok
    obtain ⟨cs,built,out⟩ := Option.bind_eq_some_iff.mp ok
    cases out
    have facts : ∀ v ∈ kids (projected i s on (.node n (.ofList cs))),
        n.history.length < (source v).history.length ∧ Increasing v := by
      intro v hv
      rw [projected_children,CanonicalSourceForest.toList_ofList] at hv
      obtain ⟨u,hu,hit⟩ := List.mem_filterMap.mp hv
      obtain ⟨k,hk,found⟩ := RingRetainedUnitPass.forOutput built hu
      obtain ⟨mode,_,eq⟩ := Option.map_eq_some_iff.mp hit
      subst v
      refine ⟨?_,ih _ _ found mode⟩
      change n.history.length < (source (projected i s mode u)).history.length
      rw [projected_source,constructed_source _ _ _ _ found,m.canonicalChildren_history n k hk]
      exact Nat.lt_succ_self _
    exact .node (fun v h => by rw [projected_source]; exact (facts v h).1) (fun v h => (facts v h).2)

private theorem depth_views (c : Cursor) (d : Nat) (h : Increasing c.tree) {v : Tree} (hit : v ∈ views d c) :
    (source c.tree).history.length ≤ (source v).history.length := by
  induction d generalizing c v with
  | zero => contradiction
  | succ d ih =>
    rcases List.mem_cons.mp hit with rfl | sub
    · exact Nat.le_refl _
    · obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp sub
      obtain ⟨depth,child⟩ := h
      exact (depth u hu).le.trans (ih (c.enter u) (child u hu) mem)

private theorem only_root (t : Tree) (h : Increasing t) :
    (allViews t).filter (fun v => source v == source t) = [t] := by
  let c : Cursor := ⟨t,none⟩
  have self : c.oriented = t := by
    cases t
    simp [c,Cursor.oriented,Cursor.sides,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.source,restoreForest]
  obtain ⟨d,fuel⟩ : ∃ d, RingCoreDirection.nodes t = d+1 := by
    obtain ⟨_,cs⟩ := t
    exact ⟨_,Nat.add_comm 1 _⟩
  change (views (RingCoreDirection.nodes t) c).filter _ = [t]
  rw [fuel]
  simp only [views,List.filter_cons,self,beq_self_eq_true,if_true,List.cons.injEq,true_and]
  apply List.filter_eq_nil_iff.mpr
  intro v hv
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hv
  obtain ⟨depth,child⟩ := h
  have later := (depth u hu).trans_le (depth_views (c.enter u) d (child u hu) mem)
  simpa using (fun eqn => (Nat.lt_irrefl _ (eqn ▸ later)) : source v ≠ source t)

/-- Even on an arbitrary submitted view, a successful restoration only
permutes existing siblings recursively. It cannot add or lose an occurrence. -/
theorem restore_sound (m : RawMolecule) (d : Nat) (v out : Tree) (ok : restore? m d v = some out) :
    Related v out := by
  induction d generalizing v out with
  | zero => contradiction
  | succ d ih =>
    unfold restore? at ok
    obtain ⟨cs,found,arr⟩ := Option.bind_eq_some_iff.mp ok
    unfold arrange? at arr
    obtain ⟨_,check,eq⟩ := Option.bind_eq_some_iff.mp arr
    cases eq
    unfold guard at check
    split at check <;> try contradiction
    rename_i perm
    have actual := of_decide_eq_true perm
    have rows := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ found
    have keep {xs ys : List Tree} (r : List.Forall₂ (fun x y => restore? m d x = some y) xs ys) :
        xs.map canonical = ys.map canonical := by
      induction r with
      | nil => rfl
      | cons one _ step => exact congrArg₂ List.cons (ih _ _ one) step
    cases v with
    | node n vs =>
      apply (related_iff _ _ _ _).mpr
      refine ⟨rfl,?_⟩
      rw [CanonicalSourceForest.toList_ofList]
      change ((kids (.node n vs)).map canonical).Perm _
      rw [keep rows]
      exact actual.map canonical

/-- Find the original focus by its complete construction record and
restore the original order on its surviving components. -/
def recover? (m : RawMolecule) (fuel : Nat) (root : Node) (traversal : Tree) : Option Tree := do
  let [v] := (allViews traversal).filter (fun v => source v == root) | none
  restore? m fuel v

/-- Exact recovery after any finite sequence of rotations of a raw
projected occurrence tree. The original tree and its atom-ordering table
are not arguments to the recovery algorithm. -/
theorem recover_rotations (m : RawMolecule) (i s : Nat → Nat → Bool) (d : Nat) (n : Node)
    (t u : Tree) (ok : RingCoreCopies.occurrenceTree? m d n = some t) (on : Bool)
    (path : Relation.ReflTransGen Rotation (projected i s on t) u) :
    recover? m (d+1) n u = some (projected i s on t) := by
  let origin := projected i s on t
  have src : source origin = n := (projected_source i s on t).trans (constructed_source _ _ _ _ ok)
  have first := only_root origin (increasing_projected m i s d n t ok on)
  rw [src] at first
  let select := fun v => source v == n
  have matched := (allViews_perm path).filter select
  have passes (xs : List Tree) : (xs.map canonical).filter select = (xs.filter select).map canonical := by
    simp [List.filter_map,Function.comp_def,select,source,source_canonical]
  rw [passes,passes] at matched
  change (((allViews origin).filter select).map canonical).Perm _ at matched
  rw [show (allViews origin).filter select = [origin] from first] at matched
  obtain ⟨v,hv,eq⟩ := List.map_eq_singleton_iff.mp matched.symm.eq_singleton
  unfold recover?
  rw [show (allViews u).filter (fun v => source v == n) = [v] from hv]
  exact (restore_related m (d+1) eq).trans (restore_projected m i s d n t ok on)

/-- Direct public form for a specified core and count-once policy. -/
theorem recover_projection (m : RawMolecule) (i s : Nat → Nat → Bool) (d : Nat) (n : Node)
    (t u : Tree) (ok : RingCoreCopies.occurrenceTree? m d n = some t)
    (path : Relation.ReflTransGen Rotation (RingCoreCopies.project i s t) u) :
    recover? m (d+1) n u = some (RingCoreCopies.project i s t) :=
  recover_rotations m i s d n t u ok true path

/-- An arbitrary downstream calculation consumes the original tree
literally, including child slots, signed frames and all refusal paths. -/
theorem centroid_query {α : Type} (read : Tree → Option α) (m : RawMolecule) (i s : Nat → Nat → Bool)
    (d : Nat) (n : Node) (t : Tree) (ok : RingCoreCopies.occurrenceTree? m d n = some t) (on : Bool) :
    let v := projected i s on t
    (recover? m (d+1) n (centroid v).val.oriented).bind read = read v := by
  dsimp only
  rw [recover_rotations _ _ _ _ _ _ _ ok on ((centroid_rotations_iff _ _).mp .refl)]
  rfl

/-- Evaluate a query from a centroid storing only the molecular input,
original construction record and rotated tree. -/
def readAtCentroid? {α : Type} (m : RawMolecule) (p : Nat) (read : Tree → Option α) (v : Tree) :=
  (recover? m (m.atomCount+3) (canonicalCenterRoot p) (centroid v).val.oriented).bind read

private theorem core_constructed (m : RawMolecule) (p : Nat) (core : RingCoreCopies.Edges) (t : Tree)
    (ok : RingAlkeneAuxiliary.coreTree? m p core = some t) :
    RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot p) = some t := by
  unfold RingAlkeneAuxiliary.coreTree? at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ans⟩ := Option.bind_eq_some_iff.mp rest
  exact ans

theorem consensus_centroid {α : Type} [DecidableEq α] (m : RawMolecule) (p : Nat)
    (core : RingCoreCopies.Edges) (t : Tree) (ok : RingAlkeneAuxiliary.coreTree? m p core = some t)
    (read : Tree → Option α) :
    RingCoreCopies.projectionConsensus? core t (readAtCentroid? m p read) =
    RingCoreCopies.projectionConsensus? core t read := by
  apply Option.ext
  intro x
  simp only [RingCoreCopies.projectionConsensus_iff]
  have each (chosen : RingCoreCopies.Edges) :
      let v := RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins chosen) t
      readAtCentroid? m p read v = read v :=
    centroid_query read m _ _ _ _ _ (core_constructed m p core t ok) true
  simp only [each]

/-- The public saturated-ring hierarchy recognizer with the evaluation
of each copy policy performed through its independently relocated tree. -/
def centroidDonors? (m : RawMolecule) (p q : Nat) : Option RingAlkeneAuxiliary.ForkTrees := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m)
  let (a,b) ← RingAlkeneAuxiliary.exterior? m p q
  let l ← RingAlkeneAuxiliary.saturatedArmKey? m p a
  let r ← RingAlkeneAuxiliary.saturatedArmKey? m p b
  guard (RawMolecule.compareCanonicalBranchKeys l r == Ordering.eq)
  let root ← RingAlkeneAuxiliary.coreTree? m p [(p,q)]
  RingCoreCopies.projectionConsensus? [(p,q)] root (readAtCentroid? m p (RingAlkeneAuxiliary.saturatedTreesIn? m p a b))

theorem centroidDonors_eq (m : RawMolecule) (p q : Nat) :
    centroidDonors? m p q = RingAlkeneAuxiliary.saturatedRingTrees? m p q := by
  unfold centroidDonors? RingAlkeneAuxiliary.saturatedRingTrees?
  cases h : RingAlkeneAuxiliary.coreTree? m p [(p,q)] with
  | none => rfl
  | some t => simp only [Option.bind_eq_bind,Option.bind_some,consensus_centroid m p _ t h]

end TetraStereo.Engine.RingOccurrenceOrder
assert_kernel_only TetraStereo.Engine.RingOccurrenceOrder.restore_related
assert_kernel_only TetraStereo.Engine.RingOccurrenceOrder.restore_projected
assert_kernel_only TetraStereo.Engine.RingOccurrenceOrder.recover_rotations
assert_kernel_only TetraStereo.Engine.RingOccurrenceOrder.centroid_query
assert_kernel_only TetraStereo.Engine.RingOccurrenceOrder.centroidDonors_eq
assert_kernel_only TetraStereo.Engine.RingOccurrenceOrder.restore_sound
