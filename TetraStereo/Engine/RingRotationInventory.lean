import TetraStereo.Engine.RingDonorCentroid
import TetraStereo.Engine.RingSourceTreeTransport

/-! Transport the entire inventory of rooted incidence trees through
a change of traversal root in one fixed expanded molecular digraph. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingRotationInventory
open OneCenter RawMolecule RingDonorCentroid RingOccurrenceTreeAgreement RingSourceTreeTransport
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary
open private pack node_eq eval_list source_canonical forest_related from TetraStereo.Engine.RingSourceTreeTransport
open private child_lt restoreForest from TetraStereo.Engine.RingDonorCentroid
private abbrev Tree := CanonicalSourceTree
private abbrev source := RingAlkeneAuxiliary.source
private abbrev kids := RingAlkeneAuxiliary.children
private abbrev bag (xs : List Tree) : Multiset Tree := xs
noncomputable section

/-- Each entry carries the whole child component and a function that
fills in its incoming component before collecting the views below it. -/
private abbrev Summary := Tree × (Multiset Tree → Multiset Tree)

private def step (n : CanonicalBranchNode) (cs : Multiset Summary) : Summary :=
  let arms := cs.map Prod.fst
  (pack n arms, fun back =>
    {pack n (back + arms)} + (cs.map fun c => c.2 {pack n (back + arms.erase c.1)}).sum)

private def summary := evaluate step

private theorem summary_eq (t : Tree) : summary t = step (source t) ((kids t).map summary : List Summary) := by
  cases t
  simp [summary,evaluate,eval_list,source,RingAlkeneAuxiliary.source,kids,RingAlkeneAuxiliary.children]

private theorem summary_tree (t : Tree) : (summary t).1 = canonical t := by
  rw [summary_eq]
  have child (u : Tree) (mem : u ∈ kids t) : (summary u).1 = canonical u := summary_tree u
  have eq := List.map_congr_left child
  cases t with
  | node n cs =>
    rw [node_eq]
    apply congrArg (pack n)
    simpa only [Multiset.map_coe,List.map_map,Function.comp_def] using congrArg bag eq
termination_by RingCoreDirection.nodes t
decreasing_by exact child_lt (⟨_,none⟩ : Cursor) mem

private theorem child_values (t : Tree) :
    (((kids t).map summary : List Summary) : Multiset Summary).map Prod.fst =
      ((kids t).map canonical : List Tree) := by
  simp [Multiset.map_coe,List.map_map,Function.comp_def,summary_tree]

private theorem joined (n : CanonicalBranchNode) (cs : Multiset Summary) (arm : Summary) :
    (step n (arm ::ₘ cs)).2 0 =
      (step n cs).2 {arm.1} + arm.2 {(step n cs).1} := by
  classical
  simp only [step,Multiset.map_cons,zero_add,Multiset.erase_cons_head,Multiset.sum_cons]
  have moved : cs.map (fun c => c.2 {pack n ((arm.1 ::ₘ cs.map Prod.fst).erase c.1)}) =
      cs.map (fun c => c.2 {pack n ({arm.1} + (cs.map Prod.fst).erase c.1)}) := by
    apply Multiset.map_congr rfl
    intro c mem
    rw [Multiset.erase_cons_tail_of_mem (Multiset.mem_map_of_mem Prod.fst mem),Multiset.singleton_add]
  rw [moved]
  simp only [← Multiset.singleton_add]
  rw [add_assoc,add_comm (arm.2 _) _]

/-- All occurrences, each viewed as the root with its complete incident
components. Every component is identified up to recursive sibling order. -/
def inventory (t : Tree) : Multiset Tree := (summary t).2 0

private theorem split_inventory (root l r : Tree) (head : source root = source l)
    (order : (kids root).Perm (r :: kids l)) :
    inventory root = (summary l).2 {(summary r).1} + (summary r).2 {(summary l).1} := by
  have eq : (((kids root).map summary : List Summary) : Multiset Summary) =
      summary r ::ₘ ((kids l).map summary : List Summary) := Quot.sound (order.map summary)
  unfold inventory
  rw [summary_eq root,head,eq,summary_eq l,joined]

theorem rotation_inventory {s t : Tree} (one : Rotation s t) : inventory s = inventory t := by
  cases one with
  | edge l r h j x y => rw [split_inventory _ l r h x,split_inventory _ r l j y,add_comm]

theorem rotations_inventory {s t : Tree} (path : Relation.ReflTransGen Rotation s t) :
    inventory s = inventory t := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans (rotation_inventory step)

theorem centroid_inventory (t : Tree) : inventory t = inventory (centroid t).val.oriented :=
  rotations_inventory ((centroid_rotations_iff _ _).mp .refl)

/-- Visit every occurrence with the production cursor, including each
repeated child. The original construction records are retained at the focus. -/
def views : Nat → Cursor → List CanonicalSourceTree
  | 0,_ => []
  | d+1,c => c.oriented :: (kids c.tree).flatMap (fun u => views d (c.enter u))

/-- Enough fuel for the entire input, independent of its traversal direction. -/
def allViews (t : Tree) := views (RingCoreDirection.nodes t) ⟨t,none⟩

private def prior (c : Cursor) := bag (c.back.toList.map canonical)
private def arms (t : Tree) := bag ((kids t).map canonical)

private theorem view_key (c : Cursor) : canonical c.oriented = pack (source c.tree) (prior c + arms c.tree) := by
  simp [Cursor.oriented,node_eq,Cursor.sides,prior,arms,bag,source,kids]

private theorem cut_key (c : Cursor) (u : Tree) (mem : u ∈ kids c.tree) :
    canonical (RingAlkeneAuxiliary.cut c.tree u c.back) =
      pack (source c.tree) (prior c + (arms c.tree).erase (canonical u)) := by
  simp only [RingAlkeneAuxiliary.cut,node_eq,CanonicalSourceForest.toList_ofList,List.map_append,
    source,prior,arms,bag]
  have er := Multiset.map_erase_of_mem canonical (bag (kids c.tree)) (x := u) mem
  simpa [bag,kids] using congrArg (fun a => pack (RingAlkeneAuxiliary.source c.tree)
    (↑(c.back.toList.map canonical) + a)) er

private theorem flatten_bag {α β : Type} (f : α → List β) (xs : List α) :
    (↑(xs.flatMap f) : Multiset β) = (xs.map (fun x => (↑(f x) : Multiset β))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,← Multiset.coe_add,ih,List.map_cons,List.sum_cons]

private theorem views_eq (d : Nat) (c : Cursor) (enough : RingCoreDirection.nodes c.tree ≤ d) :
    bag ((views d c).map canonical) = (summary c.tree).2 (prior c) := by
  induction d generalizing c with
  | zero =>
    obtain ⟨⟨_,_⟩,_⟩ := c
    simp [RingCoreDirection.nodes] at enough
  | succ d ih =>
    rw [summary_eq c.tree]
    simp only [step,child_values,views,List.map_cons,List.map_flatMap,bag,← Multiset.cons_coe,flatten_bag,view_key,Multiset.singleton_add]
    apply congrArg (Multiset.cons _)
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_map,Function.comp_def,summary_tree]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u mem
    have less := child_lt c mem
    have eq := ih (c.enter u) (by change RingCoreDirection.nodes u ≤ d; omega)
    simpa [prior,Cursor.enter,bag,cut_key c u mem,arms] using eq

/-- This inventory is exactly the output of the executable walk, counted
once per visit with complete incident components and their multiplicities. -/
theorem allViews_inventory (t : Tree) : bag ((allViews t).map canonical) = inventory t := by
  simpa [allViews,inventory,prior,bag] using views_eq (RingCoreDirection.nodes t) ⟨t,none⟩ (Nat.le_refl _)

theorem allViews_perm {s t : Tree} (path : Relation.ReflTransGen Rotation s t) :
    ((allViews s).map canonical).Perm ((allViews t).map canonical) :=
  Multiset.coe_eq_coe.mp ((allViews_inventory s).trans ((rotations_inventory path).trans (allViews_inventory t).symm))


/-- The oriented cut pairs for all incidences leaving this focus. -/
def cutsAt (t : Tree) := (kids t).map fun u => (RingAlkeneAuxiliary.cut t u none,u)

def allCuts (t : Tree) := (allViews t).flatMap cutsAt

private def pairKey (pair : Tree × Tree) := (canonical pair.1,canonical pair.2)

private def exposed (k : Tree) := (kids k).map fun u =>
  (pack (source k) ((bag (kids k)).erase u),u)

private theorem expose (v : Tree) : ((cutsAt v).map pairKey).Perm (exposed (canonical v)) := by
  let cs := (kids v).map canonical
  let take := fun u => (pack (source v) ((bag cs).erase u),u)
  have eq : (cutsAt v).map pairKey = cs.map take := by
    simp only [cutsAt,List.map_map,cs,Function.comp_def]
    apply List.map_congr_left
    intro u h
    have erased := cut_key (⟨v,none⟩ : Cursor) u h
    simpa [take,pairKey,prior,arms,cs,bag] using congrArg (fun k => (k,canonical u)) erased
  rw [eq]
  have ordered : cs.Perm (kids (canonical v)) := by
    cases v with
    | node n fs =>
      simp only [node_eq,kids,RingAlkeneAuxiliary.children,pack,CanonicalSourceForest.toList_ofList]
      exact Multiset.coe_eq_coe.mp (Multiset.coe_toList _).symm
  have head : source (canonical v) = source v := source_canonical v
  have full : bag cs = bag (kids (canonical v)) := Quot.sound ordered
  simpa [take,exposed,head,full] using ordered.map take

/-- Every oriented edge has the same two complete cut components in both
traversals, up to sibling permutations inside each component. -/
theorem allCuts_perm {s t : Tree} (path : Relation.ReflTransGen Rotation s t) :
    ((allCuts s).map pairKey).Perm ((allCuts t).map pairKey) := by
  let normal := fun u => exposed (canonical u)
  have normalize (v : Tree) : ((allCuts v).map pairKey).Perm ((allViews v).flatMap normal) := by
    simp only [allCuts,List.map_flatMap]
    exact (List.Perm.refl _).flatMap (fun u _ => expose u)
  have mid := (allViews_perm path).flatMap (f := exposed) (g := exposed) (fun _ _ => List.Perm.refl _)
  exact (normalize s).trans ((by simpa [List.flatMap_map,normal,Function.comp_def] using mid :
    ((allViews s).flatMap normal).Perm ((allViews t).flatMap normal)).trans (normalize t).symm)

private theorem focused_mem (c : Cursor) (d : Nat) (enough : RingCoreDirection.nodes c.tree ≤ d) :
    c.oriented ∈ views d c := by
  cases d with
  | zero => obtain ⟨⟨_,_⟩,_⟩ := c; simp [RingCoreDirection.nodes] at enough
  | succ d => exact List.mem_cons_self

/-- A successful original chemical history can be replayed from an
equivalent reconstruction of its original root found in the new traversal.
The returned complete incidence lists retain all occurrences. -/
theorem restore_incident {s t : Tree} (rotation : Relation.ReflTransGen Rotation s t) :
    ∃ restored ∈ allViews t, Related s restored ∧
      ∀ path rays, RingAlkeneAuxiliary.incidentAt? path none s = some rays →
        ∃ out, RingAlkeneAuxiliary.incidentAt? path none restored = some out ∧ RelatedList rays out := by
  have self : (⟨s,none⟩ : Cursor).oriented = s := by
    cases s
    simp [Cursor.oriented,Cursor.sides,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.source,restoreForest]
  have mem := focused_mem (⟨s,none⟩ : Cursor) _ (Nat.le_refl _)
  rw [self] at mem
  have other := (allViews_perm rotation).mem_iff.mp (List.mem_map_of_mem (f := canonical) mem)
  obtain ⟨found,hfound,same⟩ := List.mem_map.mp other
  exact ⟨found,hfound,same.symm,fun path _ read => incident_related path same.symm (List.Perm.refl _) read⟩


end
end TetraStereo.Engine.RingRotationInventory
assert_kernel_only TetraStereo.Engine.RingRotationInventory.centroid_inventory
assert_kernel_only TetraStereo.Engine.RingRotationInventory.allViews_perm
assert_kernel_only TetraStereo.Engine.RingRotationInventory.allCuts_perm
assert_kernel_only TetraStereo.Engine.RingRotationInventory.restore_incident
