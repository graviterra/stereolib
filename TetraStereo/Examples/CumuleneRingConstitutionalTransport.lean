import TetraStereo.Examples.CanonicalBranchNaturality
import TetraStereo.Examples.CumuleneRingLayerKeys
import TetraStereo.OneCenter.CanonicalRule3SortInvariance

/-! Successful authoritative constitutional builds retain the same comparison
under any exchange preserving the local keys and the multiset of child nodes.
Sibling sorting, including ties, is part of the transported computation. -/
namespace TetraStereo.Examples.CumuleneRingFamily.KeyExchange
open OneCenter Engine RawMolecule
open private RawTrees.compare_map from TetraStereo.Examples.CumuleneRingLayerKeys
set_option autoImplicit false

private def obs (k : CanonicalBranchKey) : CanonicalRule3Observable :=
  ⟨mapCanonicalAtomicLayers k.rule1a,k.rule1b,k.rule2,[]⟩

private theorem atomic_cmp (xs ys : RingAlkeneLocality.Layers) :
    compareSparseCanonicalLayers compareRule1aValue (mapCanonicalAtomicLayers xs) (mapCanonicalAtomicLayers ys) =
      compareSparseCanonicalLayers compareCIPAtomicLabel xs ys := by
  apply RawTrees.compare_map
  intro a b
  apply RawTrees.compare_map
  rintro ⟨p,z⟩ ⟨q,w⟩
  have labels : compareRule1aValue (canonicalLabelValue z) (canonicalLabelValue w) = compareCIPAtomicLabel z w :=
    (CanonicalBranchNaturality.compareCIPAtomicLabel_eq_compare_value z w).symm
  simp [canonicalAtomicEntryValue,compareSparseCanonicalEntry,Ordering.byKey,compareLex,labels]

private abbrev cmp := compareCanonicalRule3Observable
private local instance : Std.TransCmp cmp := compareCanonicalRule3Observable_transCmp

private theorem obs_compare (a b : CanonicalBranchKey) : cmp (obs a) (obs b) = compareCanonicalBranchKeys a b := by
  simp only [obs,cmp,compareCanonicalRule3Observable,compareConstitutionalObservable,compareCanonicalBranchKeys,
    compareLex,Ordering.byKey,atomic_cmp]
  change Ordering.then _ .eq = _
  simp

private abbrev le (a b : CanonicalRule3Observable) : Prop := (cmp a b).isGE = true
private local instance : IsTrans CanonicalRule3Observable le := ⟨fun _ _ _ => Std.TransCmp.isGE_trans (cmp := cmp)⟩
private local instance : Std.Total le := by
  constructor
  intro a b
  change (cmp a b).isGE = true ∨ (cmp b a).isGE = true
  rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]
  cases cmp a b <;> decide
private local instance : Std.Antisymm le := by
  constructor
  intro a b ab ba
  apply (compareCanonicalRule3Observable_eq_iff a b).mp
  apply Ordering.eq_eq_of_isGE_of_isGE_swap ab
  exact Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a) ▸ ba

private theorem insert_obs (a : CanonicalBranchKey) (xs ys : List CanonicalBranchKey)
    (read : insertCanonicalKey? a xs = some ys) :
    ys.map obs = (xs.map obs).orderedInsert le (obs a) := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons b xs ih =>
    unfold insertCanonicalKey? at read
    cases val : compareCanonicalBranchKeys? a b with
    | none => simp [val] at read
    | some o =>
      have eq := (obs_compare a b).trans (compareCanonicalBranchKeys_eq_of_eq_some _ _ _ val)
      rw [val] at read
      cases o with
      | lt =>
        obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp read
        simp [List.orderedInsert_cons,le,eq,ih _ hz]
      | eq => cases read; simp [List.orderedInsert_cons,le,eq]
      | gt => cases read; simp [List.orderedInsert_cons,le,eq]

private theorem sort_obs (xs ys : List CanonicalBranchKey) (read : sortCanonicalKeys? xs = some ys) :
    ys.map obs = (xs.map obs).insertionSort le := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons a xs ih =>
    obtain ⟨zs,sorted,ins⟩ := Option.bind_eq_some_iff.mp read
    rw [insert_obs _ _ _ ins,ih _ sorted]
    rfl

private theorem sorted_same {xs ys a b : List CanonicalBranchKey} (perm : (xs.map obs).Perm (ys.map obs))
    (left : sortCanonicalKeys? xs = some a) (right : sortCanonicalKeys? ys = some b) : a.map obs = b.map obs := by
  rw [sort_obs _ _ left,sort_obs _ _ right]
  exact List.Perm.eq_of_pairwise' (r := le) (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    (((List.perm_insertionSort _ _).trans perm).trans (List.perm_insertionSort _ _).symm)

private theorem assemble_same {r q : CanonicalBranchKey} {xs ys : List CanonicalBranchKey}
    (root : obs r = obs q) (kids : xs.map obs = ys.map obs) :
    obs (assembleCanonicalBranchKey r xs) = obs (assembleCanonicalBranchKey q ys) := by
  have col (f : CanonicalRule3Observable → List (List CanonicalNatEntry)) := congrArg (List.map f) kids
  have atoms := congrArg (List.map CanonicalRule3Observable.rule1a) kids
  simp only [List.map_map,Function.comp_def,obs] at atoms
  have one := congrArg CanonicalRule3Observable.rule1a root
  have two := congrArg CanonicalRule3Observable.rule1b root
  have three := congrArg CanonicalRule3Observable.rule2 root
  have d := col CanonicalRule3Observable.rule1b
  have m := col CanonicalRule3Observable.rule2
  simp only [List.map_map,Function.comp_def,obs] at one two three d m
  have app (x y : RingAlkeneLocality.Layers) : mapCanonicalAtomicLayers (x++y) = mapCanonicalAtomicLayers x ++ mapCanonicalAtomicLayers y := List.map_append
  simp only [obs,assembleCanonicalBranchKey,app,mapCanonicalAtomicLayers_mergeCanonicalAtomicChildren,
    mergeCanonicalNatChildren_eq_observed,atoms,d,m,one,two,three]

private theorem map_some {α β γ : Type} (f : α → Option β) (g : β → γ) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) : xs.map (fun x => (f x).map g) = (ys.map g).map some := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,hbs,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    simp [hb,ih _ hbs]

private theorem success_at {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) (ok : xs.mapM f = some ys) :
    ∀ x ∈ xs, ∃ b, f x = some b := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,hbs,_⟩ := Option.bind_eq_some_iff.mp rest
    simp only [List.mem_cons,forall_eq_or_imp]
    exact ⟨⟨b,hb⟩,ih _ hbs⟩

private theorem map_kids {α : Type} (ren : α → α) (f : α → Option CanonicalBranchKey)
    (xs ys : List α) (a b : List CanonicalBranchKey) (perm : (xs.map ren).Perm ys)
    (left : xs.mapM f = some a) (right : ys.mapM f = some b)
    (agree : ∀ x u v, f x = some u → f (ren x) = some v → obs u = obs v) :
    (a.map obs).Perm (b.map obs) := by
  have same (x : α) (hx : x ∈ xs) : (f x).map obs = (f (ren x)).map obs := by
    obtain ⟨u,hu⟩ := success_at f _ _ left _ hx
    obtain ⟨v,hv⟩ := success_at f _ _ right _ (perm.mem_iff.mp (List.mem_map_of_mem (f := ren) hx))
    simp [hu,hv,agree _ _ _ hu hv]
  have hp := perm.map (fun x => (f x).map obs)
  rw [map_some f obs _ _ right,List.map_map] at hp
  have eq := List.map_congr_left same
  rw [map_some f obs _ _ left] at eq
  simp only [Function.comp_def] at hp
  rw [← eq] at hp
  exact (List.map_perm_map_iff (Option.some_injective _)).mp hp

/-- A child permutation and unchanged local constitutional readings suffice to
transport the complete successful recursive key comparison. -/
theorem tie_of_exchange (m : RawMolecule) (observe : CanonicalBranchNode → Option Nat)
    (ren : CanonicalBranchNode → CanonicalBranchNode)
    (children : ∀ n, ((m.canonicalChildren n).map ren).Perm (m.canonicalChildren (ren n)))
    (terminal : ∀ n, m.canonicalTerminal n = m.canonicalTerminal (ren n))
    (localKey : ∀ n l u a b, m.canonicalRootKeyAuthoritativeWithRule1b? observe n l = some a →
      m.canonicalRootKeyAuthoritativeWithRule1b? observe (ren n) u = some b →
      mapCanonicalAtomicLayers a.rule1a = mapCanonicalAtomicLayers b.rule1a ∧ a.rule1b = b.rule1b ∧ a.rule2 = b.rule2)
    (fuel : Nat) (n : CanonicalBranchNode) (a b : CanonicalBranchKey)
    (left : m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe fuel n = some a)
    (right : m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe fuel (ren n) = some b) :
    compareCanonicalBranchKeys a b = .eq := by
  have localObs (n l u a b) (h : m.canonicalRootKeyAuthoritativeWithRule1b? observe n l = some a)
      (j : m.canonicalRootKeyAuthoritativeWithRule1b? observe (ren n) u = some b) : obs a = obs b := by
    obtain ⟨first,second,third⟩ := localKey _ _ _ _ _ h j
    simp [obs,first,second,third]
  suffices eq : obs a = obs b by rw [← obs_compare,eq]; exact (compareCanonicalRule3Observable_eq_iff _ _).2 rfl
  induction fuel generalizing n a b with
  | zero => exact localObs _ _ _ _ _ left right
  | succ d ih =>
    rw [buildCanonicalBranchKeyAuthoritativeWithRule1b] at left right
    by_cases leaf : m.canonicalTerminal n
    · rw [if_pos leaf] at left
      rw [← terminal,if_pos leaf] at right
      exact localObs _ _ _ _ _ left right
    · rw [if_neg leaf] at left
      rw [← terminal,if_neg leaf] at right
      dsimp only at left right
      split at left <;> try contradiction
      split at right <;> try contradiction
      obtain ⟨xs,lx,rest⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨ss,ls,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨r,lr,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      obtain ⟨ys,ry,rest⟩ := Option.bind_eq_some_iff.mp right
      obtain ⟨tt,rs,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨q,rq,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      exact assemble_same (localObs _ _ _ _ _ lr rq) (sorted_same (map_kids ren _ _ _ _ _ (children n) lx ry ih) ls rs)

end TetraStereo.Examples.CumuleneRingFamily.KeyExchange
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.KeyExchange.tie_of_exchange
