import TetraStereo.Engine.RingCoreDistance

/-! Direction of Rule 1a changes under a core-history extension. -/
namespace TetraStereo.Engine.RingCorePriorityDirection
open OneCenter RawMolecule RingRationalLigand RingCorePrefix
open private before project stack singleton instTransCmpTableCompareTable instTotalTableBefore
  instIsTransTableBefore from TetraStereo.Engine.RingRationalLigand
open private table key_data Pair tip_pair leaf_nil value from TetraStereo.Engine.RingCorePrefix
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut

private local instance tableTrans : Std.TransCmp compareTable := instTransCmpTableCompareTable
private local instance tableTotal : Std.Total before := instTotalTableBefore
private local instance tableIsTrans : IsTrans Table before := instIsTransTableBefore

private abbrev Entry := List Nat × ℚ
private abbrev Row := List Entry
private abbrev ec := compareSparseCanonicalEntry compareRule1aValue
private abbrev rc := compareSparseCanonicalLayer compareRule1aValue

open private compareSparseCanonicalLayer_eq_iff from TetraStereo.OneCenter.CanonicalRule3Hierarchy

private theorem rc_self (x : Row) : rc x x = .eq :=
  (compareSparseCanonicalLayer_eq_iff compareRule1aValue compareRule1aValue_eq_iff x x).mpr rfl

private theorem table_refl (x : Table) : before x x := by
  change (compareTable x x).isGE = true
  rw [show compareTable x x = .eq from (compareSparseCanonicalLayers_rat_eq_iff _ _).mpr rfl]
  rfl

private def tag (i : Nat) (x : Entry) : Entry := (i::x.1,x.2)

private theorem tag_same (i : Nat) (x y : Entry) : ec (tag i x) (tag i y) = ec x y := by
  simp [ec,tag,compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,compareCanonicalPath,List.compareLex_cons_cons]

private theorem tag_earlier {i j : Nat} (h : i < j) (x y : Entry) :
    ec (tag i x) (tag j y) = .gt ∧ ec (tag j y) (tag i x) = .lt := by
  simp [ec,tag,compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,compareCanonicalPath,
    List.compareLex_cons_cons,Nat.compare_eq_lt.mpr h, Nat.compare_eq_gt.mpr h]

private def joinRows (i : Nat) : List Row → Row
  | [] => []
  | r::rs => r.map (tag i) ++ joinRows (i+1) rs

private theorem slot_of_mem {rs : List Row} {i : Nat} {e : Entry} (mem : e ∈ joinRows i rs) :
    ∃ j ≥ i, ∃ a, e = tag j a := by
  induction rs generalizing i with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_append.mp mem with here | there
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp here
      exact ⟨i,le_rfl,a,rfl⟩
    · obtain ⟨j,le,a,eq⟩ := ih there
      exact ⟨j,by omega,a,eq⟩

private theorem segment (i : Nat) (a b : Row) (xs ys : List Row) :
    rc (a.map (tag i) ++ joinRows (i+1) xs) (b.map (tag i) ++ joinRows (i+1) ys) =
      (rc a b).then (rc (joinRows (i+1) xs) (joinRows (i+1) ys)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys' =>
      cases e : joinRows (i+1) xs with
      | nil => rfl
      | cons x rest =>
        obtain ⟨j,le,z,eq⟩ := slot_of_mem (show x ∈ joinRows (i+1) xs by simp [e])
        have cmp := (tag_earlier (by omega : i < j) y z).2
        simp [rc,compareSparseCanonicalLayer,List.compareLex,eq,cmp]
  | cons x a ih =>
    cases b with
    | nil =>
      cases e : joinRows (i+1) ys with
      | nil => rfl
      | cons y rest =>
        obtain ⟨j,le,z,eq⟩ := slot_of_mem (show y ∈ joinRows (i+1) ys by simp [e])
        have cmp := (tag_earlier (by omega : i < j) x z).1
        simp [rc,compareSparseCanonicalLayer,List.compareLex,eq,cmp]
    | cons y b =>
      cases e : ec x y <;>
        simp only [List.map_cons,List.cons_append,rc,compareSparseCanonicalLayer,
          List.compareLex_cons_cons,tag_same,e,Ordering.then]
      exact ih b

private theorem joined_compare {xs ys : List Row} (len : xs.length = ys.length) (i : Nat) :
    rc (joinRows i xs) (joinRows i ys) = xs.compareLex rc ys := by
  induction xs generalizing i ys with
  | nil => cases ys <;> first | rfl | simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [joinRows,segment,List.compareLex_cons_cons,ih (by simpa using len)]

/-- Inserting into two descending lists is equivalent to passing down
the lesser of the two current values and emitting the greater. -/
private def pass (a : Table) : List Table → List Table
  | [] => [a]
  | x::xs => if before a x then a :: pass x xs else x :: pass a xs

private theorem pass_sorted (a : Table) (xs : List Table) (ordered : (a::xs).Pairwise before) :
    pass a xs = a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    simp [pass,first x (by simp),ih x tail]

private theorem pass_insert (a : Table) (xs : List Table) (ordered : xs.Pairwise before) :
    pass a xs = xs.orderedInsert before a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases le : before a x
    · simp only [pass,List.orderedInsert,if_pos le,pass_sorted x xs ordered]
    · simp only [pass,List.orderedInsert,if_neg le,ih (List.pairwise_cons.mp ordered).2]

private theorem pass_mono {xs ys : List Table} (paired : List.Forall₂ before xs ys)
    {a b : Table} (ab : before a b) : List.Forall₂ before (pass a xs) (pass b ys) := by
  induction paired generalizing a b with
  | nil => exact .cons ab .nil
  | @cons x y xs ys xy paired ih =>
    have transitive {r s t : Table} (rs : before r s) (st : before s t) : before r t :=
      Std.TransCmp.isGE_trans (cmp := compareTable) rs st
    by_cases ax : before a x <;> by_cases by' : before b y
    · rw [pass,pass,if_pos ax,if_pos by']
      exact .cons ab (ih xy)
    · rw [pass,pass,if_pos ax,if_neg by']
      have yb : before y b := (Std.Total.total (r := before) b y).resolve_left by'
      exact .cons (transitive ax xy) (ih (transitive xy yb))
    · rw [pass,pass,if_neg ax,if_pos by']
      have xa : before x a := (Std.Total.total (r := before) a x).resolve_left ax
      exact .cons (transitive xa ab) (ih (transitive ab by'))
    · rw [pass,pass,if_neg ax,if_neg by']
      exact .cons xy (ih ab)

private theorem sort_mono {xs ys : List Table} (paired : List.Forall₂ before xs ys) :
    List.Forall₂ before (xs.insertionSort before) (ys.insertionSort before) := by
  induction paired with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.insertionSort_cons,List.insertionSort_cons,
      ← pass_insert _ _ (List.pairwise_insertionSort _ _),← pass_insert _ _ (List.pairwise_insertionSort _ _)]
    exact pass_mono ih h

private abbrev height (ts : List Table) (init : Nat) := ts.foldl (fun k t => max k t.length) init

private theorem tail_height (ts : List Table) (n : Nat) :
    height (ts.map List.tail) (n-1) = height ts n - 1 := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    simp only [height,List.map_cons,List.foldl_cons,List.length_tail]
    rw [show max (n-1) (t.length-1) = max n t.length - 1 by omega]
    exact ih _

private theorem head_merge (ts : List Table) (i d : Nat) :
    (ts.zipIdx i).flatMap (fun t => prefixCanonicalAtomicValueLayer t.2 (t.1.getD d [])) =
      joinRows i (ts.map (fun t => t.getD d [])) := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.zipIdx_cons,List.flatMap_cons,List.map_cons,joinRows,ih]
    rfl

private theorem merge_succ (ts : List Table) (pos : 0 < height ts 0) :
    mergeAtomicValueObserved ts = joinRows 0 (ts.map (fun t => t.getD 0 [])) ::
      mergeAtomicValueObserved (ts.map List.tail) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have tail := tail_height ts 0
  change height (ts.map List.tail) 0 = height ts 0 - 1 at tail
  unfold mergeAtomicValueObserved
  dsimp only
  unfold height at hk tail
  rw [tail,hk,List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def,head_merge,Nat.add_one_sub_one]
  congr 1
  apply List.map_congr_left
  intro d _
  congr 1
  simp [List.getD_eq_getElem?_getD,List.getElem?_tail]

private theorem empty_of_height (xs : List Table) (zero : height xs 0 = 0) (t : Table) (mem : t ∈ xs) : t = [] := by
  have le := RawLocalizedActualConstructedKeyTransport.le_foldl_max_of_mem
    (xs.map List.length) 0 t.length (List.mem_map_of_mem mem)
  rw [List.foldl_map] at le
  exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (le.trans_eq zero))

private theorem height_zero (xs : List Table) (empty : ∀ t ∈ xs, t = []) : height xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have eq := empty t (by simp)
    subst t
    exact ih (fun u h => empty u (by simp [h]))

private theorem lex_ge {xs ys : List Row} (h : List.Forall₂ (fun a b => (rc a b).isGE = true) xs ys) :
    (xs.compareLex rc ys).isGE = true := by
  induction h with
  | nil => rfl
  | @cons x y xs ys xy _ ih => cases e : rc x y <;> simp_all [List.compareLex]

private theorem merge_mono {xs ys : List Table} (paired : List.Forall₂ before xs ys) :
    before (mergeAtomicValueObserved xs) (mergeAtomicValueObserved ys) := by
  by_cases zero : height xs 0 = 0
  · have emp (t : Table) (ht : t ∈ ys) : t = [] := by
      have corresponding {as bs : List Table} (h : List.Forall₂ before as bs) (hmem : t ∈ bs) :
          ∃ x ∈ as, before x t := by
        induction h with
        | nil => contradiction
        | cons head tail ih =>
          rcases List.mem_cons.mp hmem with rfl | later
          · exact ⟨_,by simp,head⟩
          · obtain ⟨x,mem,rel⟩ := ih later
            exact ⟨x,by simp [mem],rel⟩
      obtain ⟨x,hx,rel⟩ := corresponding paired ht
      have := empty_of_height _ zero _ hx
      subst x
      cases t <;> first | rfl | contradiction
    have z := height_zero ys emp
    simp only [height] at zero z
    simp [mergeAtomicValueObserved,zero,z,before,compareTable,compareSparseCanonicalLayers,List.compareLex]
  by_cases other : height ys 0 = 0
  · simp only [height] at other
    simp [mergeAtomicValueObserved,other,before,compareTable,compareSparseCanonicalLayers]
    cases List.range (height xs 0) <;> rfl
  have heads := paired.imp (S := fun t u : Table => (rc (t.getD 0 []) (u.getD 0 [])).isGE = true) (by
    intro t u h
    cases t with
    | nil => cases u with
      | nil => rfl
      | cons => contradiction
    | cons x xs => cases u with
      | nil => cases x <;> rfl
      | cons y ys =>
        simp only [before,compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons] at h
        cases e : rc x y <;> simp_all)
  have pairs : List.Forall₂ (fun a b => (rc a b).isGE = true)
      (xs.map (fun t => t.getD 0 [])) (ys.map (fun t => t.getD 0 [])) := by
    simpa only [List.forall₂_map_left_iff,List.forall₂_map_right_iff] using heads
  have ge := lex_ge pairs
  rw [merge_succ xs (Nat.pos_of_ne_zero zero),merge_succ ys (Nat.pos_of_ne_zero other)]
  simp only [before,compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons]
  have headEq := joined_compare pairs.length_eq 0
  unfold rc at headEq
  rw [headEq]
  change ((List.compareLex rc _ _).then _).isGE = true
  cases cmp : (xs.map (fun t => t.getD 0 [])).compareLex rc (ys.map (fun t => t.getD 0 [])) with
  | lt => rw [cmp] at ge; contradiction
  | gt => rfl
  | eq =>
    have equal : xs.map (fun t => t.getD 0 []) = ys.map (fun t => t.getD 0 []) :=
      (compareSparseCanonicalLayers_rat_eq_iff _ _).mp cmp
    have tails : List.Forall₂ before (xs.map List.tail) (ys.map List.tail) := by
      clear headEq heads pairs ge cmp zero other
      induction paired with
      | nil => exact .nil
      | @cons x y xs ys xy _ ih =>
        obtain ⟨h,rest⟩ := List.cons.inj equal
        refine .cons ?_ (ih rest)
        cases x with
        | nil => cases y <;> first | rfl | contradiction
        | cons tx xs => cases y with
          | nil => cases xs <;> rfl
          | cons ty ys =>
            change tx = ty at h
            subst ty
            simp only [before,compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons] at xy
            change ((rc tx tx).then (compareTable xs ys)).isGE = true at xy
            rwa [rc_self,Ordering.eq_then] at xy
    exact merge_mono tails
termination_by height xs 0
decreasing_by
  have h := tail_height xs 0
  change height (xs.map List.tail) 0 = height xs 0 - 1 at h
  omega

private theorem same_root (z : ℚ) {xs ys : List Table} (paired : List.Forall₂ before xs ys) :
    before (stack z xs) (stack z ys) := by
  have h := merge_mono (sort_mono paired)
  change (compareTable (([([],z)] : Row) :: _) (([([],z)] : Row) :: _)).isGE = true
  simp only [compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons]
  change ((rc [([],z)] [([],z)]).then _).isGE = true
  rw [rc_self,Ordering.eq_then]
  exact h

open private Pair.label Pair.seen Pair.seeds Pair.child_pair from TetraStereo.Engine.RingCorePrefix

private theorem pruned_pair {m extra} (fuel : Nat) {l r} (h : Pair m extra l r) :
    before (table m fuel l) (table m fuel r) := by
  induction fuel generalizing l r with
  | zero =>
    simp only [table,Pair.label h]
    apply table_refl
  | succ f ih =>
    by_cases stop : r.forcedLeaf = true
    · simp only [table,leaf_nil stop,List.map_nil,Pair.label h]
      change (compareTable (([([],value m r)] : Row) :: _) [[([],value m r)]]).isGE = true
      simp only [compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons]
      change ((rc [([],value m r)] [([],value m r)]).then _).isGE = true
      rw [rc_self,Ordering.eq_then]
      cases mergeAtomicValueObserved (((m.canonicalChildren l).map (table m f)).insertionSort before) <;> rfl
    · have liveR : r.forcedLeaf = false := Bool.eq_false_iff.mpr stop
      have liveL : l.forcedLeaf = false := by
        cases e : l.forcedLeaf <;> simp_all [Pair.seen h]
      simp only [table,Pair.label h,expand m l liveL,expand m r liveR,← Pair.seeds h,List.map_map]
      apply same_root
      simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
      exact fun s _ => ih (Pair.child_pair h s)

open private raw_tip from TetraStereo.Engine.RingCorePrefix

open private distance from TetraStereo.Engine.RingCoreDistance

private theorem distance_lt {m goals fuel blocked front k}
    (hit : distance m goals fuel blocked front = some k) : k < fuel := by
  induction fuel generalizing blocked front k with
  | zero => contradiction
  | succ f ih =>
    rw [distance] at hit
    split at hit
    · contradiction
    split at hit
    · cases hit; omega
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hit
    have := ih hd
    omega

private theorem firstSphere_bound {m older extra p v k}
    (hit : RingCoreDistance.firstSphere? m older extra p v = some k) : k ≤ (m.atomCount+1)+1 := by
  unfold RingCoreDistance.firstSphere? at hit
  split at hit
  · cases hit; omega
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hit
  have := distance_lt hd
  omega

/-- For an ordinary entry bond, a core extension can only lower the Rule 1a
rank of this same ligand. The graph search decides strictness without
constructing either complete key. -/
theorem ordinary_arm_order {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (leading shared : List Nat) (p a : Nat) (bond : 0 < m.bondOrder a p)
    (edge : shared ≠ [] ∨ m.isTrigonalPyramidalOxidoRootEdge p a = false ∨ leading = [])
    {short long : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m (shared ++ [p]) a = some short)
    (hy : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) a = some long) :
    RingEndocyclicClosure.rule1a short long =
      (if (RingCoreDistance.firstSphere? m shared.reverse leading.reverse p a).isSome then .gt else .eq) := by
  obtain ⟨bx,_⟩ := raw_tip shared hx
  obtain ⟨by',absent⟩ := raw_tip (leading ++ shared) hy
  rw [List.reverse_append] at by'
  have fresh : a ∉ leading.reverse := by simpa using (fun h => absent (List.mem_append_left _ h) : a ∉ leading)
  have h := pruned_pair (m.atomCount+1) (tip_pair (m := m) (older := shared.reverse) fresh (by simpa using edge))
  rw [← (key_data _ _ _ _ _ bx).1,← (key_data _ _ _ _ _ by').1] at h
  change (compareTable (mapCanonicalAtomicLayers short.rule1a) (mapCanonicalAtomicLayers long.rule1a)).isGE = true at h
  rw [compare_projection] at h
  change (RingEndocyclicClosure.rule1a short long).isGE = true at h
  have eqv := arm_prefix_iff well unique leading shared p a hx hy
  have flag := RingCoreDistance.firstSphere_spec well unique shared.reverse leading.reverse p a (m.atomCount+1)
    fresh bond (Nat.le_refl _)
  cases sphere : RingCoreDistance.firstSphere? m shared.reverse leading.reverse p a with
  | none =>
    simp [sphere] at flag ⊢
    exact eqv.mpr flag
  | some k =>
    have bound : k ≤ (m.atomCount+1)+1 := by
      -- A successful BFS returns a sphere within its physical search budget.
      exact firstSphere_bound sphere
    have ne : RingEndocyclicClosure.rule1a short long ≠ .eq := by
      have changed := flag.mpr ⟨k,sphere,bound⟩
      intro eq
      rw [eqv.mp eq] at changed
      contradiction
    cases ord : RingEndocyclicClosure.rule1a short long <;> simp_all

open private instAntisymmTableBefore from TetraStereo.Engine.RingRationalLigand
open private sphere_two oxido_width from TetraStereo.Engine.RingCorePrefix
open private take_table strict_take from TetraStereo.Engine.RingCoreDistance

private local instance tableAntisymm : Std.Antisymm before := instAntisymmTableBefore

private theorem above_empty (t : Table) : before t [] := by cases t <;> rfl

private theorem sort_perm {xs ys : List Table} (h : xs.Perm ys) :
    xs.insertionSort before = ys.insertionSort before :=
  List.Perm.eq_of_pairwise' (r := before) (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _) (((List.perm_insertionSort _ _).trans h).trans
      (List.perm_insertionSort _ _).symm)

private theorem stack_pad (z : ℚ) (ts : List Table) : stack z (ts ++ [[]]) = stack z ts := by
  have sorted : (ts ++ [[]]).insertionSort before = ts.insertionSort before ++ [[]] := by
    apply List.Perm.eq_of_pairwise' (r := before) (List.pairwise_insertionSort _ _)
    · simp [List.pairwise_append,List.pairwise_insertionSort]
      exact fun a _ => above_empty a
    · exact (List.perm_insertionSort _ _).trans ((List.perm_insertionSort before ts).append_right [[]]).symm
  simp [stack,sorted,mergeAtomicValueObserved,List.foldl_append,List.zipIdx_append,
    prefixCanonicalAtomicValueLayer]

private theorem stack_extra (z : ℚ) (t : Table) (ts : List Table) :
    before (stack z (t::ts)) (stack z ts) := by
  have paired : List.Forall₂ before (ts ++ [t]) (ts ++ [[]]) := by
    induction ts with
    | nil => exact .cons (above_empty _) .nil
    | cons a _ ih => exact .cons (table_refl a) ih
  have h := same_root z paired
  rw [stack_pad] at h
  have sorted := sort_perm (show ([t] ++ ts).Perm (ts ++ [t]) from List.perm_append_comm)
  change (t :: ts).insertionSort before = (ts ++ [t]).insertionSort before at sorted
  simpa only [stack,sorted] using h

/-- For the first two spheres, a newly encountered ring duplicate and the
real child it replaces contribute the same label. A π child retains the
same directed parent bond and hence the same rational label. -/
private theorem child_root_value (m : RawMolecule) (v p : Nat) (hs : List Nat) (s : Nat × Nat) :
    table m 0 (child (tip v p hs) s) = table m 0 (child (tip v p []) s) := by
  by_cases copy : s.2 = 0 <;> by_cases visited : s.1 = v ∨ s.1 = p ∨ s.1 ∈ hs <;>
    by_cases old : s.1 = v ∨ s.1 = p <;>
    simp [table,value,child,canonicalRule1aLabelAuthoritative?,copy,visited,old,tip]

private theorem oxido_first_two {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (p v j : Nat) (tail : List Nat) (ox : m.isTrigonalPyramidalOxidoRootEdge p v = true) :
    compareTable (table m 1 (tip v p [])) (table m 1 (tip v p (j::tail))) = .lt := by
  let l := tip v p []
  let r := tip v p (j::tail)
  let read := fun s => table m 0 (child l s)
  let ts := (m.canonicalChildCopies l).map read
  have copies := (oxido_child_copies m well unique p v j tail ox).map read
  have perm : ((m.canonicalChildren r).map (table m 0)).Perm (read (p,1)::ts) := by
    rw [expand m r rfl,List.map_map]
    simpa only [r,l,ts,read,Function.comp_def,child_root_value,List.map_cons] using copies
  have left : (m.canonicalChildren l).map (table m 0) = ts := by
    simp only [ts,read,expand m l rfl,List.map_map,Function.comp_def]
  have weak : before (table m 1 r) (table m 1 l) := by
    have h := stack_extra (value m l) (read (p,1)) ts
    change before (stack (value m r) ((m.canonicalChildren r).map (table m 0)))
      (stack (value m l) ((m.canonicalChildren l).map (table m 0)))
    rw [left]
    simp only [stack,sort_perm perm]
    exact h
  have different : table m 1 l ≠ table m 1 r := by
    intro eq
    have lengths := congrArg (fun t : Table => (t.getD 1 []).length) eq
    simp only [sphere_two] at lengths
    have plus := oxido_width m well unique p v j tail ox
    change (m.canonicalChildren r).length = (m.canonicalChildren l).length + 1 at plus
    omega
  change (compareTable (table m 1 r) (table m 1 l)).isGE = true at weak
  rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := table m 1 r) (b := table m 1 l)] at weak
  change compareTable (table m 1 l) (table m 1 r) = .lt
  cases ord : compareTable (table m 1 l) (table m 1 r) with
  | lt => rfl
  | eq => exact False.elim (different ((compareSparseCanonicalLayers_rat_eq_iff _ _).mp ord))
  | gt => simp [ord] at weak

/-- Direction of a visible change, comparing the shorter history to the longer one. -/
def changeDirection (m : RawMolecule) (older extra : List Nat) (p v : Nat) : Ordering :=
  if older.isEmpty && !extra.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v then .lt else .gt

/-- The signed comparison of a short-core arm with its extended-core arm.
The singleton P/S oxido entry strictly gains at sphere II. Every other
entry weakens exactly on a sensitive return, including in polycycles. -/
def predictedOrder (m : RawMolecule) (older extra : List Nat) (p v : Nat) : Ordering :=
  if older.isEmpty && !extra.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v then .lt
  else if (RingCoreDistance.firstSphere? m older extra p v).isSome then .gt else .eq

theorem arm_order {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (leading shared : List Nat) (p v : Nat) (bond : 0 < m.bondOrder v p)
    {short long : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some short)
    (hy : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some long) :
    RingEndocyclicClosure.rule1a short long = predictedOrder m shared.reverse leading.reverse p v := by
  by_cases edge : shared ≠ [] ∨ m.isTrigonalPyramidalOxidoRootEdge p v = false ∨ leading = []
  · rw [ordinary_arm_order well unique leading shared p v bond edge hx hy]
    rcases edge with old | ox | empty
    · simp [predictedOrder,old]
    · simp [predictedOrder,ox]
    · simp [predictedOrder,empty]
  push_neg at edge
  obtain ⟨rfl,ox,nonempty⟩ := edge
  have ox' : m.isTrigonalPyramidalOxidoRootEdge p v = true := by simpa using ox
  obtain ⟨bx,_⟩ := raw_tip [] hx
  obtain ⟨by',_⟩ := raw_tip (leading ++ []) hy
  simp only [List.append_nil,List.reverse_nil] at bx by' ⊢
  cases rev : leading.reverse with
  | nil => simp_all
  | cons j tail =>
    rw [rev] at by'
    simp only [predictedOrder,List.isEmpty_nil,List.isEmpty_cons,Bool.not_false,ox',
      Bool.true_and,if_true]
    change compareSparseCanonicalLayers compareCIPAtomicLabel _ _ = .lt
    rw [← compare_projection]
    change compareTable (project short) (project long) = .lt
    rw [(key_data _ _ _ _ _ bx).1,(key_data _ _ _ _ _ by').1]
    let x := table m (m.atomCount+1) (tip v p [])
    let y := table m (m.atomCount+1) (tip v p (j::tail))
    have two : compareTable (x.take 2) (y.take 2) = .lt := by
      rw [show x.take 2 = _ from take_table m 1 _ (by omega) _,
          show y.take 2 = _ from take_table m 1 _ (by omega) _]
      exact oxido_first_two well unique p v j tail ox'
    exact (strict_take rc 2 x y (by rw [show (x.take 2).compareLex rc (y.take 2) = .lt from two]; decide)).trans two

/-- The sign at every observation depth follows from one physical graph
search; no truncated arm builds are required. Sphere I counts as one. -/
theorem arm_order_through {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (leading shared : List Nat) (p v : Nat) (bond : 0 < m.bondOrder v p)
    {short long : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some short)
    (hy : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some long)
    (f : Nat) (budget : f ≤ m.atomCount+1) :
    compareTable ((mapCanonicalAtomicLayers short.rule1a).take (f+1))
        ((mapCanonicalAtomicLayers long.rule1a).take (f+1)) =
      (if (RingCoreDistance.firstSphere? m shared.reverse leading.reverse p v).any (· ≤ f+1)
       then changeDirection m shared.reverse leading.reverse p v else .eq) := by
  let x := mapCanonicalAtomicLayers short.rule1a
  let y := mapCanonicalAtomicLayers long.rule1a
  have diff := RingCoreDistance.arm_first_sphere well unique leading shared p v bond hx hy f budget
  have full := arm_order well unique leading shared p v bond hx hy
  change compareSparseCanonicalLayers compareCIPAtomicLabel _ _ = _ at full
  rw [← compare_projection] at full
  change compareTable x y = _ at full
  by_cases seen : ∃ s, RingCoreDistance.firstSphere? m shared.reverse leading.reverse p v = some s ∧ s ≤ f+1
  · obtain ⟨s,hs,le⟩ := seen
    simp only [hs,Option.any_some,decide_eq_true le,if_true]
    have ne : compareTable (x.take (f+1)) (y.take (f+1)) ≠ .eq :=
      fun eq => diff.mpr ⟨s,hs,le⟩ ((compareSparseCanonicalLayers_rat_eq_iff _ _).mp eq)
    refine ((strict_take rc (f+1) x y ne).symm.trans full).trans ?_
    simp [predictedOrder,changeDirection,hs]
  · have equal := (compareSparseCanonicalLayers_rat_eq_iff _ _).mpr (not_ne_iff.mp (fun h => seen (diff.mp h)))
    cases hs : RingCoreDistance.firstSphere? m shared.reverse leading.reverse p v with
    | none => exact equal
    | some s =>
      have late : ¬ s ≤ f+1 := fun le => seen ⟨s,hs,le⟩
      simpa only [Option.any_some,decide_eq_false late,if_false] using equal

/-- A simple bonded route in the admitted constitutional domain supplies both
complete arm keys as well as the signed answer through every prefix. -/
theorem path_order {m : RawMolecule} (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (leading shared : List Nat) (p v : Nat)
    (simple : (leading ++ (shared ++ [p,v])).Nodup)
    (bound : ∀ a ∈ leading ++ (shared ++ [p,v]), a < m.atomCount)
    (edges : (leading ++ (shared ++ [p,v])).IsChain (fun a b => 0 < m.bondOrder a b)) :
    ∃ x y, RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some x ∧
      RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some y ∧
      RingEndocyclicClosure.rule1a x y = predictedOrder m shared.reverse leading.reverse p v ∧
      ∀ f ≤ m.atomCount+1, compareTable ((mapCanonicalAtomicLayers x.rule1a).take (f+1))
        ((mapCanonicalAtomicLayers y.rule1a).take (f+1)) =
        (if (RingCoreDistance.firstSphere? m shared.reverse leading.reverse p v).any (· ≤ f+1)
         then changeDirection m shared.reverse leading.reverse p v else .eq) := by
  obtain ⟨x,y,hx,hy,_⟩ := path_prefix_iff admit valence matching leading shared p v simple bound edges
  have incoming : 0 < m.bondOrder v p := by
    rw [bondOrder_symm]
    exact (List.isChain_cons_cons.mp edges.right_of_append.right_of_append).1
  exact ⟨x,y,hx,hy,arm_order admit.1 admit.2 leading shared p v incoming hx hy,
    arm_order_through admit.1 admit.2 leading shared p v incoming hx hy⟩

end TetraStereo.Engine.RingCorePriorityDirection
assert_kernel_only TetraStereo.Engine.RingCorePriorityDirection.ordinary_arm_order
assert_kernel_only TetraStereo.Engine.RingCorePriorityDirection.arm_order
assert_kernel_only TetraStereo.Engine.RingCorePriorityDirection.arm_order_through
assert_kernel_only TetraStereo.Engine.RingCorePriorityDirection.path_order
