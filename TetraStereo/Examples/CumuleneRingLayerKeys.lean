import TetraStereo.Examples.CumuleneRingSortedTrees

/-! Transport the exact sparse nuclear-charge keys used by the production donor
sorter through arbitrary sibling permutations at every occurrence and depth. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private RingAlkeneLocality.assemble RingAlkeneLocality.leaf from TetraStereo.Engine.RingAlkeneLocality
open private RingAlkeneAuxiliary.forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
set_option autoImplicit false

abbrev NuclearKey := List (List CanonicalNatEntry)

private abbrev cmp := compareSparseCanonicalLayers (compare : Nat → Nat → Ordering)
private abbrev before (a b : NuclearKey) := (cmp a b).isGE
private abbrev precedes (a b : NuclearKey) : Prop := before a b = true

private local instance : Std.TransCmp cmp := by
  unfold cmp compareSparseCanonicalLayers compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
  infer_instance

private local instance : IsTrans NuclearKey precedes :=
  ⟨fun _ _ _ => Std.TransCmp.isGE_trans (cmp := cmp)⟩

private local instance : Std.Total precedes := by
  constructor
  intro a b
  change (cmp a b).isGE = true ∨ (cmp b a).isGE = true
  rw [Std.OrientedCmp.eq_swap (a := b) (b := a) (cmp := cmp)]
  cases cmp a b <;> decide

private local instance : Std.Antisymm precedes := by
  constructor
  intro a b hab hba
  apply (compareSparseCanonicalLayers_nat_eq_iff a b).mp
  apply Ordering.eq_eq_of_isGE_of_isGE_swap hab
  exact Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a) ▸ hba

private theorem sort_as_insertion (l : List NuclearKey) :
    sortDescBy before l = l.insertionSort precedes := by
  have ins (a : NuclearKey) (xs : List NuclearKey) :
      insertDescBy before a xs = xs.orderedInsert precedes a := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [insertDescBy,List.orderedInsert_cons,precedes,ih]
  induction l with
  | nil => rfl
  | cons a xs ih => rw [sortDescBy,List.insertionSort_cons,ih,ins]

private theorem sort_perm_eq {xs ys : List NuclearKey} (h : xs.Perm ys) :
    sortDescBy before xs = sortDescBy before ys := by
  apply List.Perm.eq_of_pairwise' (r := precedes)
  · rw [sort_as_insertion]; exact List.pairwise_insertionSort _ _
  · rw [sort_as_insertion]; exact List.pairwise_insertionSort _ _
  · rw [sort_as_insertion,sort_as_insertion]
    exact ((List.perm_insertionSort _ _).trans h).trans (List.perm_insertionSort _ _).symm

private def encodeEntry (e : CanonicalNatEntry) : CanonicalAtomicEntry := (e.1,⟨e.2,1⟩)
def encodeKey (key : NuclearKey) : RingAlkeneLocality.Layers := key.map (List.map encodeEntry)

private theorem compare_map {α β : Type} (f : α → β) (c : α → α → Ordering) (d : β → β → Ordering)
    (agree : ∀ x y, d (f x) (f y) = c x y) (xs ys : List α) :
    List.compareLex d (xs.map f) (ys.map f) = List.compareLex c xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.map_cons,List.compareLex_cons_cons,agree,ih]

theorem compare_encoded (a b : NuclearKey) :
    compareSparseCanonicalLayers compareCIPAtomicLabel (encodeKey a) (encodeKey b) = cmp a b := by
  apply compare_map
  intro l r
  apply compare_map
  rintro ⟨p,x⟩ ⟨q,y⟩
  simp [encodeEntry,compareSparseCanonicalEntry,Ordering.byKey,compareLex,compareCIPAtomicLabel,
    CIPAtomicLabel.effectiveDenominator]

private theorem sort_encode (xs : List NuclearKey) :
    sortDescBy (fun x y => compareSparseCanonicalLayers compareCIPAtomicLabel x y != .lt) (xs.map encodeKey) =
      (sortDescBy before xs).map encodeKey := by
  let test := fun x y => compareSparseCanonicalLayers compareCIPAtomicLabel x y != .lt
  have ins (x : NuclearKey) (ys : List NuclearKey) :
      insertDescBy test (encodeKey x) (ys.map encodeKey) = (insertDescBy before x ys).map encodeKey := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,insertDescBy,test,compare_encoded] at ih ⊢
      cases eq : cmp x y <;> simp_all [before]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,sortDescBy,ih]
    exact ins _ _

private def stack (z : Nat) (sorted : List NuclearKey) : NuclearKey :=
  let height := sorted.foldl (fun depth k => max depth k.length) 0
  [([],z)] :: (List.range height).map fun d => sorted.zipIdx.flatMap fun (k,slot) =>
    (k.getD d []).map fun (path,charge) => (slot :: path,charge)

private def layerStep (z : Nat) (xs : Multiset (Nat → NuclearKey)) : Nat → NuclearKey
  | 0 => [[([],z)]]
  | d+1 => Quotient.liftOn (xs.map (fun x => x d))
      (fun keys => stack z (sortDescBy before keys)) (fun _ _ h => congrArg (stack z) (sort_perm_eq h))

/-- Canonical charge layers on an unordered atomic-number tree, up to a given depth. -/
def shapeKey (t : Priority.Tree) (d : Nat) : NuclearKey := foldShape layerStep t d

private theorem shape_step (z : Nat) (cs : List Priority.Tree) (d : Nat) :
    shapeKey (.node z cs) (d+1) = stack z (sortDescBy before (cs.map (fun t => shapeKey t d))) := by
  simp [shapeKey,foldShape,layerStep,List.map_map,Function.comp_def]

private theorem encode_stack (z : Nat) (xs : List NuclearKey) :
    encodeKey (stack z (sortDescBy before xs)) =
      RingAlkeneLocality.assemble z (xs.map encodeKey) := by
  unfold RingAlkeneLocality.assemble
  rw [sort_encode]
  generalize sortDescBy before xs = sorted
  have height (n : Nat) : (sorted.map encodeKey).foldl (fun h k => max h k.length) n =
      sorted.foldl (fun h k => max h k.length) n := by simp [List.foldl_map,encodeKey]
  simp only [stack,encodeKey,List.map_cons,RingAlkeneLocality.leaf,height,List.singleton_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply,List.map_flatMap,List.zipIdx_map,List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨key,i⟩ _
  simp [prefixCanonicalAtomicLayer,encodeEntry,encodeKey,List.getD_eq_getElem?_getD,List.getElem?_map,
    Function.comp_def,List.map_map]
  cases key[d]? <;> simp [List.map_map,Function.comp_def,encodeEntry]

/-- Every finite-depth key read on a physical tree is the encoded multiset
fold of its charge tree. This transports the actual sorting and slot prefixes. -/
theorem atomicLayers_shape (m : RawMolecule) (d : Nat) (t : Priority.Tree) :
    RingAlkeneLocality.atomicLayers m d t = encodeKey (shapeKey (atomicTree m t) d) := by
  induction d generalizing t with
  | zero => cases t; simp [RingAlkeneLocality.atomicLayers,RingAlkeneLocality.leaf,atomicTree,shapeKey,foldShape,layerStep,encodeKey,encodeEntry]
  | succ d ih =>
    cases t with
    | node v cs =>
      simp only [RingAlkeneLocality.atomicLayers,atomicTree,shape_step,List.map_map,encode_stack]
      congr 1
      simp [Function.comp_def,ih]

/-- Exact production keys for the four donor rays, as a permutation of the
canonical keys on the symbolic rays. The depth is free, including production fuel. -/
theorem sorted_donor_layer_keys (k i d : Nat) (s : RingCoreCopies.Edges) (arm : i < 2) (sub : s.Sublist (interior k)) :
    let rays := Priority.donorRays ((interior k).map (fun e => !s.contains e))
    ∃ ys, sortedDonorTrees? k i s = some ys ∧
      (ys.map (fun t => RingAlkeneLocality.atomicLayers (molecule k) d (RingAlkeneAuxiliary.forwardTree t))).Perm
        ([rays.incoming,rays.outgoing,rays.pendant,.node 1 []].map (fun t => encodeKey (shapeKey t d))) := by
  obtain ⟨ys,read,all⟩ := general_sorted_donor_trees k i s arm sub
  refine ⟨ys,read,?_⟩
  have p := (all layerStep).map (fun f => encodeKey (f d))
  simpa only [List.map_map,Function.comp_def,atomicLayers_shape,shapeKey] using p

end TetraStereo.Examples.CumuleneRingFamily.RawTrees
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.sorted_donor_layer_keys
