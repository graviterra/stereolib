import TetraStereo.Examples.CumuleneRingLayerKeys

/-! Identify the symbolic first differing sphere inside the finite, unpadded
production keys. The layer at a missing depth contributes no positional entries. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private Priority.sphere Priority.cmp Priority.layer_self Priority.c Priority.h Priority.meth Priority.stem
  Priority.methyl Priority.axis Priority.branch Priority.sortedFork Priority.walk Priority.move Priority.pendant
  Priority.Junction Priority.move_eq_stem Priority.sortedFork_stem Priority.depth Priority.order
  Priority.senior_child Priority.fork_over_closure Priority.stem_step Priority.axis_carbon Priority.branch_carbon
  Priority.compare_entry Priority.entry_self from TetraStereo.Examples.CumuleneRingFamily
open private layerStep encodeEntry stack before precedes sort_as_insertion shape_step from TetraStereo.Examples.CumuleneRingLayerKeys
set_option autoImplicit false

private abbrev key (t : Priority.Tree) (d : Nat) := encodeKey (shapeKey t d)
private abbrev compareKeys := compareSparseCanonicalLayers compareCIPAtomicLabel

private def Correct (t : Priority.Tree) (fuel : Nat) :=
  ∀ j, (key t fuel).getD j [] = Priority.sphere j [] t

private theorem prefix_sphere (j : Nat) (p q : List Nat) (t : Priority.Tree) :
    Priority.sphere j (p++q) t =
      (Priority.sphere j q t).map (fun (path,z) => (p++path,z)) := by
  induction j generalizing t q with
  | zero => cases t; rfl
  | succ j ih =>
    cases t with
    | node z cs =>
      simp only [Priority.sphere,List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨child,i⟩ _
      rw [List.append_assoc,ih]

private theorem height_bound (xs : List NuclearKey) (n : Nat) :
    n ≤ xs.foldl (fun h k => max h k.length) n ∧
      ∀ v ∈ xs, v.length ≤ xs.foldl (fun h k => max h k.length) n := by
  induction xs generalizing n with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hn,hks⟩ := ih (max n k.length)
    simp only [List.foldl_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨by omega,by omega,hks⟩

private theorem read_encoded (ks : NuclearKey) (j : Nat) :
    (encodeKey ks).getD j [] = (ks.getD j []).map encodeEntry := by
  simp only [encodeKey,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ks[j]? <;> rfl

private theorem stack_layer (z : Nat) (xs : List NuclearKey) (j : Nat) :
    (encodeKey (stack z xs)).getD (j+1) [] = xs.zipIdx.flatMap (fun (k,i) =>
      prefixCanonicalAtomicLayer i ((encodeKey k).getD j [])) := by
  rw [read_encoded]
  let height := xs.foldl (fun h k => max h k.length) 0
  by_cases inside : j < height
  · dsimp [height] at inside
    simp only [stack,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_range inside,Option.map_some,Option.getD_some,List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨k,i⟩ _
    rw [← List.getD_eq_getElem?_getD,← List.getD_eq_getElem?_getD,read_encoded]
    simp [prefixCanonicalAtomicLayer,encodeEntry,List.map_map,Function.comp_def]
  · have hlen : (List.range height).length ≤ j := by simpa using Nat.le_of_not_gt inside
    dsimp [height] at hlen
    simp only [stack,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_eq_none hlen,Option.map_none,Option.getD_none,List.map_nil]
    symm
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨k,i⟩ hi
    have bound := (height_bound xs 0).2 k (List.fst_mem_of_mem_zipIdx hi)
    change k.length ≤ height at bound
    simp [encodeKey,List.getElem?_eq_none (by omega : k.length ≤ j),prefixCanonicalAtomicLayer]

private theorem node_correct (z d : Nat) (cs : List Priority.Tree)
    (children : ∀ t ∈ cs, Correct t d)
    (ordered : (cs.map (fun t => shapeKey t d)).Pairwise precedes) :
    Correct (.node z cs) (d+1) := by
  intro j
  rw [show key (.node z cs) (d+1) = _ from congrArg encodeKey (shape_step z cs d)]
  rw [sort_as_insertion,ordered.insertionSort_eq]
  cases j with
  | zero => rfl
  | succ j =>
    rw [stack_layer]
    simp only [Priority.sphere,List.zipIdx_map,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨t,i⟩ ht
    simp only [Prod.map_apply,id_eq]
    rw [← show key t d = encodeKey (shapeKey t d) from rfl,children _ (List.fst_mem_of_mem_zipIdx ht)]
    exact (prefix_sphere j [i] [] t).symm

private theorem leaf_correct (z d : Nat) : Correct (.node z []) d := by
  cases d with
  | zero => intro j; cases j <;> simp [key,shapeKey,foldShape,layerStep,encodeKey,encodeEntry,Priority.sphere]
  | succ d => exact node_correct z d [] (by simp) (by simp)

private theorem first_key (x y : RingAlkeneLocality.Layers) (d : Nat) (o : Ordering)
    (same : ∀ i, i<d → x.getD i [] = y.getD i [])
    (hit : Priority.cmp (x.getD d []) (y.getD d []) = o) (strict : o ≠ .eq) :
    compareKeys x y = o := by
  have emptyL (l : List CanonicalAtomicEntry) : Priority.cmp [] l = .eq ∨ Priority.cmp [] l = .lt := by
    cases l <;> (first | exact Or.inl rfl | exact Or.inr rfl)
  have emptyR (l : List CanonicalAtomicEntry) : Priority.cmp l [] = .eq ∨ Priority.cmp l [] = .gt := by
    cases l <;> (first | exact Or.inl rfl | exact Or.inr rfl)
  induction d generalizing x y with
  | zero =>
    cases x with
    | nil =>
      cases y with
      | nil => exact hit
      | cons b ys =>
        have h := emptyL b
        change Priority.cmp [] b = o at hit
        rw [hit] at h
        exact (h.resolve_left strict).symm
    | cons a xs =>
      cases y with
      | nil =>
        have h := emptyR a
        change Priority.cmp a [] = o at hit
        rw [hit] at h
        exact (h.resolve_left strict).symm
      | cons b ys =>
        change Priority.cmp a b = o at hit
        change List.compareLex Priority.cmp (a::xs) (b::ys) = o
        rw [List.compareLex_cons_cons,hit]
        cases o <;> simp_all
  | succ d ih =>
    cases x with
    | nil =>
      cases y with
      | nil => exact hit
      | cons b ys =>
        have h := emptyL ((b::ys).getD (d+1) [])
        change Priority.cmp [] _ = o at hit
        rw [hit] at h; exact (h.resolve_left strict).symm
    | cons a xs =>
      cases y with
      | nil =>
        have h := emptyR ((a::xs).getD (d+1) [])
        change Priority.cmp _ [] = o at hit
        rw [hit] at h; exact (h.resolve_left strict).symm
      | cons b ys =>
        have eql : a=b := same 0 (by omega)
        subst b
        change List.compareLex Priority.cmp (a::xs) (a::ys) = o
        rw [List.compareLex_cons_cons,Priority.layer_self]
        exact ih xs ys (fun i hi => same (i+1) (by omega)) hit

private theorem first_compares {a b : Priority.Tree} {d depth : Nat} {o : Ordering}
    (left : Correct a d) (right : Correct b d)
    (f : Priority.First a b depth o) (strict : o ≠ .eq) : compareKeys (key a d) (key b d) = o := by
  apply first_key _ _ depth _ _ _ strict
  · intro i hi; rw [left,right]; exact (f []).1 i hi
  · rw [left,right]; exact (f []).2

private abbrev Ready (t : Priority.Tree) (n : Nat) := ∀ d, n ≤ d → Correct t d
private abbrev Ahead (a b : Priority.Tree) (d : Nat) := precedes (shapeKey a d) (shapeKey b d)

private theorem ahead_of_gt {a b : Priority.Tree} {d : Nat} (h : compareKeys (key a d) (key b d) = .gt) :
    Ahead a b d := by
  change (_ : Ordering).isGE = true
  exact congrArg Ordering.isGE ((compare_encoded _ _).symm.trans h)

private theorem ahead_of_lt {a b : Priority.Tree} {d : Nat} (h : compareKeys (key a d) (key b d) = .lt) :
    Ahead b a d := by
  let cmpN := compareSparseCanonicalLayers (compare : Nat → Nat → Ordering)
  haveI : Std.TransCmp cmpN := by
    unfold cmpN compareSparseCanonicalLayers compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
    infer_instance
  change (cmpN _ _).isGE = true
  rw [Std.OrientedCmp.eq_swap (cmp := cmpN)]
  exact congrArg (fun o => o.swap.isGE) ((compare_encoded _ _).symm.trans h)

private theorem ahead_self (a : Priority.Tree) (d : Nat) : Ahead a a d := by
  change (_ : Ordering).isGE = true
  exact congrArg Ordering.isGE ((compareSparseCanonicalLayers_nat_eq_iff _ _).2 rfl)

private theorem carbon_gt_h (xs : List Priority.Tree) (d : Nat) (ok : Correct (Priority.c xs) d) :
    compareKeys (key (Priority.c xs) d) (key Priority.h d) = .gt := by
  apply first_compares ok (leaf_correct 1 d) (depth := 0) _ (by decide)
  intro p
  exact ⟨by omega, by simp [Priority.sphere,Priority.c,Priority.cmp,compareSparseCanonicalLayer,
    List.compareLex,Priority.compare_entry]; rfl⟩

private theorem meth_ready {t : Priority.Tree} {n : Nat} (hc : ∃ xs, t = Priority.c xs) (ok : Ready t n) :
    Ready (Priority.meth t) (n+1) := by
  obtain ⟨xs,rfl⟩ := hc
  rintro (_ | d) hd
  · omega
  have ct := ok d (by omega)
  apply node_correct
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro u (rfl|rfl|rfl) <;> first | exact ct | exact leaf_correct _ _
  · have h := ahead_of_gt (carbon_gt_h xs d ct)
    simpa [List.pairwise_cons,Ahead] using And.intro h (ahead_self Priority.h d)

private theorem stem_carbon (n : Nat) {t : Priority.Tree} (h : ∃ xs, t = Priority.c xs) :
    ∃ xs, Priority.stem n t = Priority.c xs := by
  cases n with
  | zero => exact h
  | succ n => exact ⟨_,rfl⟩

private theorem stem_ready (n : Nat) {t : Priority.Tree} {m : Nat} (hc : ∃ xs, t = Priority.c xs) (ok : Ready t m) :
    Ready (Priority.stem n t) (m+n) := by
  induction n with
  | zero => exact ok
  | succ n ih => exact meth_ready (stem_carbon _ hc) ih

private theorem methyl_ready : Ready Priority.methyl 1 := by
  rintro (_ | d) hd
  · omega
  apply node_correct
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at ht
    exact ht ▸ leaf_correct 1 d
  · simpa [List.pairwise_cons,Ahead] using ahead_self Priority.h d

private theorem branch_ready (n : Nat) : Ready (Priority.branch n) (n+2) := by
  induction n with
  | zero => exact meth_ready ⟨_,rfl⟩ methyl_ready
  | succ n ih =>
    rintro (_ | d) hd
    · omega
    apply node_correct
    · simpa using ih d (by omega)
    · simp


private theorem nonempty_gt_leaf (x : Priority.Tree) (xs : List Priority.Tree) (d : Nat)
    (ct : Correct (Priority.c (x::xs)) d) :
    Ahead (Priority.c (x::xs)) (Priority.c []) d := by
  apply ahead_of_gt
  apply first_compares ct (leaf_correct 6 d) (depth := 1) _ (by decide)
  intro p
  constructor
  · intro j hj
    have := Nat.lt_one_iff.mp hj
    subst j
    rfl
  · cases x
    simp [Priority.sphere,Priority.c,List.zipIdx,Priority.cmp,compareSparseCanonicalLayer,List.compareLex]

private theorem axis_ready (bs : List Bool) (back : Bool) : Ready (Priority.axis back bs) (bs.length+3) := by
  induction bs generalizing back with
  | nil =>
    rintro (_ | d) hd
    · omega
    have m := methyl_ready (d-1) (by simp at hd; omega)
    have ch : Correct (Priority.c [Priority.methyl,Priority.h]) d := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hd; omega : d ≠ 0)
      apply node_correct
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro t (rfl|rfl)
        · exact m
        · exact leaf_correct _ _
      · simpa [List.pairwise_cons,Ahead] using ahead_of_gt (carbon_gt_h _ _ m)
    have order := nonempty_gt_leaf _ _ _ ch
    have leaf : Correct (Priority.c []) d := leaf_correct 6 d
    cases back <;> apply node_correct
    all_goals simp [List.pairwise_cons] <;> tauto
  | cons b bs ih =>
    rintro (_ | d) hd
    · omega
    have ch := ih b d (by simp at hd; omega)
    have ne : ∃ x xs, Priority.axis b bs = Priority.c (x::xs) := by cases bs <;> exact ⟨_,_,rfl⟩
    obtain ⟨x,xs,hx⟩ := ne
    have order := nonempty_gt_leaf x xs d (hx ▸ ch)
    rw [← hx] at order
    have diagonal := ahead_self (Priority.c []) d
    have leaf : Correct (Priority.c []) d := leaf_correct 6 d
    cases back <;> cases b <;> apply node_correct
    all_goals simp [List.pairwise_cons] <;> tauto

private theorem pendant_ready (k : Nat) : Ready (Priority.pendant k) (2*k+7) := by
  have fork : Ready (Priority.c [Priority.stem (k+2) Priority.methyl,Priority.branch k]) (k+4) := by
    rintro (_ | d) hd
    · omega
    have a := stem_ready (k+2) (t := Priority.methyl) ⟨_,rfl⟩ methyl_ready d (by omega)
    have b := branch_ready k d (by omega)
    apply node_correct
    · simpa using And.intro a b
    · suffices ord : Ahead (Priority.stem (k+2) Priority.methyl) (Priority.branch k) d by
        simpa [List.pairwise_cons,Ahead] using ord
      apply ahead_of_gt
      cases k with
      | zero =>
        apply first_key _ _ 2 _ _ _ (by decide : Ordering.gt ≠ .eq)
        · intro j hj; rw [a,b]
          interval_cases j <;> decide +kernel
        · rw [a,b]; decide +kernel
      | succ k => exact first_compares a b (Priority.pendant_sort k) (by decide)
  simpa only [Priority.pendant,show k+4+(k+3)=2*k+7 by omega] using
    stem_ready (k+3) ⟨_,rfl⟩ fork


private def closingRay (k : Nat) := Priority.stem (k+3) (Priority.c [])
private def donorSide (k : Nat) := Priority.c [Priority.pendant k,closingRay k,Priority.h]

private theorem closing_ready (k : Nat) : Ready (closingRay k) (k+3) :=
  by simpa [closingRay] using stem_ready (k+3) (m := 0) ⟨_,rfl⟩ (fun d _ => leaf_correct 6 d)

private theorem donor_ready (bs : List Bool) : Ready (donorSide bs.length) (2*bs.length+8) := by
  let k := bs.length
  rintro (_ | d) hd
  · omega
  have p := pendant_ready k d (by dsimp [k]; omega)
  have o := closing_ready k d (by dsimp [k]; omega)
  have h := leaf_correct 1 d
  have higher := (Priority.ring_priorities bs).2.2
  change Priority.First (Priority.pendant k) (closingRay k) _ .gt at higher
  have po := ahead_of_gt (first_compares p o higher (by decide))
  have ph := ahead_of_gt (carbon_gt_h _ _ p)
  have oh := ahead_of_gt (carbon_gt_h _ _ o)
  apply node_correct
  · simpa using And.intro p (And.intro o h)
  · simpa [List.pairwise_cons,Ahead] using And.intro (And.intro po ph) oh

private theorem fork_ready (bs : List Bool) :
    Ready (Priority.sortedFork bs (Priority.stem (bs.length+3) (donorSide bs.length))) (3*bs.length+12) := by
  rintro (_ | d) hd
  · omega
  have ax := axis_ready bs false d (by omega)
  have other := stem_ready (bs.length+3) ⟨_,rfl⟩ (donor_ready bs) d (by omega)
  have f := Priority.senior_child bs [Priority.stem (bs.length+1) (donorSide bs.length),Priority.h,Priority.h]
  have cmp := first_compares ax other f (by split <;> decide)
  rw [Priority.sortedFork_stem]
  split <;> rename_i flag
  · rw [if_pos flag] at cmp
    apply node_correct
    · simpa using And.intro ax other
    · simpa [List.pairwise_cons,Ahead] using ahead_of_gt cmp
  · rw [if_neg flag] at cmp
    apply node_correct
    · simpa using And.intro other ax
    · simpa [List.pairwise_cons,Ahead] using ahead_of_lt cmp

private theorem incoming_ready (bs : List Bool) : Ready (Priority.donorRays bs).incoming (4*bs.length+15) := by
  have forkCarbon : ∃ xs, Priority.sortedFork bs (Priority.stem (bs.length+3) (donorSide bs.length)) = Priority.c xs := by
    rw [Priority.sortedFork_stem]; split <;> exact ⟨_,rfl⟩
  simp only [Priority.donorRays,Priority.move_eq_stem]
  change Ready (Priority.stem _ (Priority.sortedFork bs (Priority.stem _ (donorSide bs.length)))) _
  have eq : 3*bs.length+12+(bs.length+3) = 4*bs.length+15 := by omega
  rw [← eq]
  exact stem_ready _ forkCarbon (fork_ready bs)

/-- At every order and retained-edge mask, the finite keys used by the
production comparison strictly order all four donor rays. Only the relative
order of the incoming ring ray and the pendant depends on the mask. -/
theorem donor_key_priorities (bs : List Bool) (d : Nat) (room : 4*bs.length+15 ≤ d) :
    let rays := Priority.donorRays bs
    let compareRay := fun a b => compareSparseCanonicalLayers compareCIPAtomicLabel
      (encodeKey (shapeKey a d)) (encodeKey (shapeKey b d))
    compareRay rays.incoming rays.pendant = (if bs.contains true then .gt else .lt) ∧
    compareRay rays.incoming rays.outgoing = .gt ∧ compareRay rays.pendant rays.outgoing = .gt ∧
    compareRay rays.incoming (.node 1 []) = .gt ∧ compareRay rays.pendant (.node 1 []) = .gt ∧
    compareRay rays.outgoing (.node 1 []) = .gt := by
  dsimp only
  have a := incoming_ready bs d room
  have b := pendant_ready bs.length d (by omega)
  have c := closing_ready bs.length d (by omega)
  obtain ⟨ab,ac,bc⟩ := Priority.ring_priorities bs
  refine ⟨first_compares a b ab (by split <;> decide),
    first_compares a c ac (by decide),first_compares b c bc (by decide),?_,
    carbon_gt_h _ _ b,carbon_gt_h _ _ c⟩
  simp only [Priority.donorRays,Priority.move_eq_stem] at a ⊢
  exact carbon_gt_h _ _ a


end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.donor_key_priorities
