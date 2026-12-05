import TetraStereo.Engine.RingCorePrefix

/-! Locate the earliest observable return using only the physical bond graph. -/
namespace TetraStereo.Engine.RingCoreDistance
open OneCenter RawMolecule RingCorePrefix
open private terminal_iff from TetraStereo.Engine.RingCorePrefix
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private plain from TetraStereo.Engine.RingConstitutionalBoundary

/-- Count the bond-order slots incident on the physical atom. The ordinary
incoming bond removes exactly one of these on a real exterior arrival. -/
def slots (m : RawMolecule) (v : Nat) : Nat :=
  ((m.canonicalIncidentNeighbors v).map (m.bondOrder v)).sum

private theorem can_expand {m : RawMolecule} (well : m.WellFormed) {p v j : Nat} {older : List Nat}
    (incoming : 0 < m.bondOrder v p) :
    m.canonicalChildren (tip v p (j::older)) ≠ [] ↔ 1 < slots m v := by
  let n := tip v p (j::older)
  have deep : 3 ≤ n.history.length := by simp [n,tip]
  have mem : (p,0) ∈ m.canonicalSeedCopies n :=
    (mem_canonicalSeedCopies_iff _ _ well _ _).mpr ⟨incoming,by simpa [plain deep,n,tip] using incoming⟩
  have size : (m.canonicalSeedCopies n).length = slots m v := by
    simp [canonicalSeedCopies,List.length_flatMap,n,tip,canonicalBondOrder,slots]
  change m.canonicalChildren n ≠ [] ↔ _
  rw [← List.length_pos_iff,expand m n rfl,List.length_map,canonicalChildCopies_eq_erase_seed,
    eraseCanonicalParentCopy_eq_erase]
  change 0 < ((m.canonicalSeedCopies n).erase (p,0)).length ↔ _
  rw [List.length_erase_of_mem mem,size]
  omega

private theorem leaf_hidden (m : RawMolecule) (extra : List Nat) (f : Nat) {n : CanonicalBranchNode}
    (leaf : n.forcedLeaf = true) : exposed m extra f n = false := by
  cases f <;> simp [exposed,canonicalTerminal,leaf]

private theorem outward {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (extra : List Nat) (v p f : Nat) (older : List Nat) :
    (∃ c ∈ m.canonicalChildren (tip v p older), exposed m extra f c = true) ↔
    ∃ w ∈ m.canonicalIncidentNeighbors v, w ∉ v::p::older ∧
      exposed m extra f (tip w v (p::older)) = true := by
  let n := tip v p older
  change (∃ c ∈ m.canonicalChildren n, _) ↔ _
  rw [expand m n rfl]
  constructor
  · rintro ⟨c,mem,found⟩
    obtain ⟨⟨w,i⟩,seed,rfl⟩ := List.mem_map.mp mem
    have live : (child n (w,i)).forcedLeaf = false := by
      apply Bool.eq_false_iff.mpr
      intro leaf
      rw [leaf_hidden m extra f leaf] at found
      contradiction
    have zero : i = 0 := by
      by_contra hz
      simp [child,CanonicalBranchNode.forcedLeaf,hz] at live
    subst i
    have fresh : w ∉ n.history := by
      intro old
      simp [child,CanonicalBranchNode.forcedLeaf,old] at live
    rw [canonicalChildCopies_eq_filter_seed _ _ unique] at seed
    have bond := ((mem_canonicalSeedCopies_iff _ _ well _ _).mp (List.mem_filter.mp seed).1).1
    have eq : child n (w,0) = tip w v (p::older) := by
      simp [child,fresh]
      rfl
    exact ⟨w,(mem_canonicalIncidentNeighbors_iff _ _ well _).mpr bond,fresh,eq ▸ found⟩
  · rintro ⟨w,adj,fresh,found⟩
    have old : w ∉ n.history := fresh
    have diff : w ≠ p := fun eq => fresh (by simp [eq])
    have bond := (mem_canonicalIncidentNeighbors_iff _ _ well _).mp adj
    have seed : (w,0) ∈ m.canonicalChildCopies n := by
      rw [canonicalChildCopies_eq_filter_seed _ _ unique]
      exact List.mem_filter.mpr ⟨(mem_canonicalSeedCopies_iff _ _ well _ _).mpr
        ⟨bond,AuthoritativeCIPValenceBondingNumber.canonicalBondOrder_pos_of_bondOrder_pos _ _ _ bond⟩,
        by simp [n,tip,diff]⟩
    have eq : child n (w,0) = tip w v (p::older) := by
      simp [child,old]
      rfl
    exact ⟨_,List.mem_map.mpr ⟨_,seed,rfl⟩,eq.symm ▸ found⟩

/-- A bounded ordinary walk. The fixed blocked atoms cannot be entered.
With budget one the only candidate is the starting atom. -/
private def Walks (m : RawMolecule) (goal : Nat → Prop) (blocked : List Nat) : Nat → Nat → Prop
  | 0,_ => False
  | n+1,v => goal v ∨ ∃ w ∈ m.canonicalIncidentNeighbors v, w ∉ blocked ∧ Walks m goal blocked n w

private theorem more {m goal blocked v} {d e : Nat} (le : d ≤ e)
    (walk : Walks m goal blocked d v) : Walks m goal blocked e v := by
  induction d generalizing e v with
  | zero => contradiction
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      rcases walk with hit | ⟨w,edge,fresh,rest⟩
      · exact Or.inl hit
      · exact Or.inr ⟨w,edge,fresh,ih (by omega) rest⟩

private theorem allow {m goal} {less blocked : List Nat} (sub : less ⊆ blocked)
    {d v} (walk : Walks m goal blocked d v) : Walks m goal less d v := by
  induction d generalizing v with
  | zero => contradiction
  | succ d ih =>
    rcases walk with hit | ⟨w,edge,fresh,rest⟩
    · exact Or.inl hit
    · exact Or.inr ⟨w,edge,fun old => fresh (sub old),ih rest⟩

/-- Either a walk can avoid all further visits to the current frontier, or
one can restart at its last visit to a frontier atom with strictly less
budget. This also gives individual branch-local cycle excision. -/
private theorem avoid_frontier {m goal blocked} (front : List Nat) {d v} (walk : Walks m goal blocked d v) :
    Walks m goal (front ++ blocked) d v ∨
      ∃ a ∈ front, Walks m goal (front ++ blocked) (d-1) a := by
  induction d generalizing v with
  | zero => contradiction
  | succ d ih =>
    rcases walk with hit | ⟨w,edge,fresh,rest⟩
    · exact Or.inl (Or.inl hit)
    · rcases ih rest with suffix | ⟨a,mem,restart⟩
      · by_cases h : w ∈ front
        · exact Or.inr ⟨w,h,suffix⟩
        · exact Or.inl (Or.inr ⟨w,edge,by simp [h,fresh],suffix⟩)
      · exact Or.inr ⟨a,mem,more (by omega) restart⟩

private theorem avoid_start {m goal blocked d v} :
    Walks m goal blocked d v ↔ Walks m goal (v::blocked) d v := by
  refine ⟨fun h => ?_,allow (by simp)⟩
  rcases avoid_frontier [v] h with kept | ⟨a,mem,restart⟩
  · exact kept
  · obtain rfl : a = v := by simpa using mem
    exact more (by omega) restart

private def goalAt (m : RawMolecule) (extra : List Nat) (v : Nat) : Prop :=
  v ∈ extra ∧ 1 < slots m v

private theorem exposed_walk {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (extra : List Nat) (fuel p v : Nat) (older : List Nat)
    (incoming : 0 < m.bondOrder v p) (deepAtGoal : older ≠ [] ∨ v ∉ extra) :
    exposed m extra fuel (tip v p older) = true ↔ Walks m (goalAt m extra) (p::older) fuel v := by
  induction fuel generalizing v p older with
  | zero => simp [exposed,Walks]
  | succ f ih =>
    let n := tip v p older
    have eligible : (m.canonicalChildren n ≠ [] ∧ v ∈ extra) ↔ goalAt m extra v := by
      cases older with
      | nil => simp [goalAt,deepAtGoal.resolve_left (by simp)]
      | cons j tail => simp [n,can_expand well incoming,goalAt,and_comm]
    have one : exposed m extra (f+1) n = true ↔ goalAt m extra v ∨
        ∃ c ∈ m.canonicalChildren n, exposed m extra f c = true := by
      rw [← eligible]
      cases terminal : m.canonicalTerminal n with
      | true =>
        simp [exposed,terminal,(terminal_iff m n).mp terminal]
      | false =>
        have nonempty : m.canonicalChildren n ≠ [] := by
          intro empty; have := (terminal_iff m n).mpr empty; simp_all
        simp [exposed,terminal,nonempty,List.any_eq_true]
        rfl
    rw [one,outward well unique extra v p f older,avoid_start]
    simp only [Walks]
    apply or_congr_right
    apply exists_congr
    intro w
    apply and_congr_right
    intro edge
    apply and_congr_right
    intro _
    have bond := (mem_canonicalIncidentNeighbors_iff _ _ well _).mp edge
    apply ih
    · rwa [bondOrder_symm]
    · simp

private def next (m : RawMolecule) (front seen : List Nat) : List Nat :=
  ((front.flatMap m.canonicalIncidentNeighbors).filter fun w => !seen.contains w).dedup

private theorem next_mem {m front seen w} : w ∈ next m front seen ↔
    (∃ v ∈ front, w ∈ m.canonicalIncidentNeighbors v) ∧ w ∉ seen := by
  simp [next,List.mem_flatMap]

private def reaches (m : RawMolecule) (goal : Nat → Prop) (blocked front : List Nat) (d : Nat) :=
  ∃ v ∈ front, Walks m goal blocked d v

private theorem next_reaches (m : RawMolecule) (goal : Nat → Prop) (blocked front : List Nat)
    (miss : ∀ v ∈ front, ¬goal v) (d : Nat) :
    reaches m goal blocked front (d+1) ↔
      reaches m goal (front ++ blocked) (next m front (front ++ blocked)) d := by
  constructor
  · rintro ⟨v,hv,h⟩
    have exit : ∃ u ∈ front, Walks m goal (front ++ blocked) (d+1) u := by
      rcases avoid_frontier front h with walk | ⟨u,hu,walk⟩
      · exact ⟨v,hv,walk⟩
      · exact ⟨u,hu,more (by omega) walk⟩
    obtain ⟨u,hu,path⟩ := exit
    obtain ⟨w,adj,fresh,rest⟩ := path.resolve_left (miss u hu)
    exact ⟨w,next_mem.mpr ⟨⟨u,hu,adj⟩,fresh⟩,rest⟩
  · rintro ⟨w,mem,walk⟩
    obtain ⟨⟨u,hu,edge⟩,fresh⟩ := next_mem.mp mem
    exact ⟨u,hu,Or.inr ⟨w,edge,fun h => fresh (List.mem_append_right _ h),
      allow (fun _ h => List.mem_append_right _ h) walk⟩⟩




private def distance (m : RawMolecule) (goals : List Nat) : Nat → List Nat → List Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,blocked,front =>
    if front.isEmpty then none
    else if front.any goals.contains then some 0
    else
      let seen := front ++ blocked
      (distance m goals fuel seen (next m front seen)).map (· + 1)

/-- One BFS run supplies every smaller depth threshold as well. -/
private theorem distance_spec (m : RawMolecule) (goals : List Nat) (budget : Nat)
    (blocked front : List Nat) (d : Nat) (le : d ≤ budget) :
    reaches m (· ∈ goals) blocked front d ↔
      ∃ k, distance m goals budget blocked front = some k ∧ k < d := by
  induction budget generalizing blocked front d with
  | zero =>
    obtain rfl : d = 0 := by omega
    simp [reaches,Walks,distance]
  | succ b ih =>
    by_cases empty : front = []
    · simp [empty,reaches,distance]
    by_cases hit : ∃ v ∈ front, v ∈ goals
    · obtain ⟨v,hv,hg⟩ := hit
      have got : front.any goals.contains = true := List.any_eq_true.mpr ⟨v,hv,by simpa using hg⟩
      cases d with
      | zero => simp [reaches,Walks,distance,empty,got]
      | succ d => exact iff_of_true ⟨v,hv,Or.inl hg⟩ (by simp [distance,empty,got])
    · have miss : ∀ v ∈ front, v ∉ goals := by simpa using hit
      have got : front.any goals.contains = false := by simpa [List.any_eq_false] using miss
      cases d with
      | zero => simp [reaches,Walks]
      | succ d =>
        rw [next_reaches _ _ _ _ miss,ih _ _ d (by omega)]
        simp [distance,empty,got,Option.map_eq_some_iff]

/-- The first observation depth, expressed as a one-based sphere from the
ligand (sphere I). `none` means the complete physical search found no
sensitive return. The oxido entry effect is already visible in sphere II. -/
def firstSphere? (m : RawMolecule) (older extra : List Nat) (p v : Nat) : Option Nat :=
  if older.isEmpty && !extra.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v then some 2
  else
    let goals := extra.filter fun a => 1 < slots m a
    (distance m goals (m.atomCount+1) (p::older) [v]).map (· + 2)

theorem firstSphere_spec {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (older extra : List Nat) (p v fuel : Nat) (fresh : v ∉ extra)
    (incoming : 0 < m.bondOrder v p) (budget : fuel ≤ m.atomCount+1) :
    changes m older extra p v fuel = true ↔
      ∃ s, firstSphere? m older extra p v = some s ∧ s ≤ fuel+1 := by
  by_cases edge : (older.isEmpty && !extra.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v) = true
  · cases fuel <;> simp_all [changes,firstSphere?,exposed,Bool.and_assoc]
  · have off : (older.isEmpty && !extra.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v) = false :=
      Bool.eq_false_iff.mpr edge
    have reduction : changes m older extra p v fuel = exposed m extra fuel (tip v p older) := by
      unfold changes
      cases h : (fuel != 0) <;> simp only [Bool.false_and,Bool.true_and,Bool.false_or,off]
    rw [reduction,exposed_walk well unique extra fuel p v older incoming (.inr fresh)]
    let goals := extra.filter fun a => 1 < slots m a
    have g : goalAt m extra = (· ∈ goals) := by funext a; apply propext; simp [goals,goalAt]
    rw [g]
    have spec := distance_spec m goals (m.atomCount+1) (p::older) [v] fuel budget
    simp only [reaches,List.mem_singleton,exists_eq_left] at spec
    rw [spec]
    simp [firstSphere?,off,goals,Option.map_eq_some_iff]

open RingRationalLigand RawLocalizedActualConstructedKeyTransport
open private table count key_data value compare_pair tip_pair sphere_two oxido_width from
  TetraStereo.Engine.RingCorePrefix
open private before singleton stack project instAntisymmTableBefore instTotalTableBefore
  instIsTransTableBefore from TetraStereo.Engine.RingRationalLigand

/-- Forgetting the farthest spheres can turn a strict comparison into a
tie, but cannot reverse a lexicographic ordering. -/
private theorem take_ge {α : Type} (cmp : α → α → Ordering) (n : Nat) (xs ys : List α)
    (ge : (xs.compareLex cmp ys).isGE) :
    ((xs.take n).compareLex cmp (ys.take n)).isGE := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    cases xs <;> cases ys <;> try exact ge
    rename_i x xs y ys
    cases ord : cmp x y <;> simp [List.compareLex,ord] at ge ⊢
    exact ih _ _ ge

private theorem take_sort (ts : List Table) (n : Nat) :
    (ts.insertionSort before).map (List.take n) = (ts.map (List.take n)).insertionSort before := by
  letI : Std.Total before := instTotalTableBefore
  letI : IsTrans Table before := instIsTransTableBefore
  letI : Std.Antisymm before := instAntisymmTableBefore
  apply List.Perm.eq_of_pairwise' (r := before)
  · apply (List.pairwise_insertionSort before ts).map
    exact fun x y h => take_ge _ _ _ _ h
  · exact List.pairwise_insertionSort _ _
  · exact ((List.perm_insertionSort _ _).map _).trans (List.perm_insertionSort _ _).symm

private abbrev height (ts : List Table) (acc : Nat) :=
  ts.foldl (fun k t => max k t.length) acc

private theorem take_height (ts : List Table) (n acc : Nat) :
    height (ts.map (List.take n)) (min n acc) = min n (height ts acc) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    simp only [height,List.map_cons,List.foldl_cons,List.length_take]
    rw [show max (min n acc) (min n t.length) = min n (max acc t.length) by omega]
    exact ih _

private theorem take_merge (ts : List Table) (n : Nat) :
    (mergeAtomicValueObserved ts).take n = mergeAtomicValueObserved (ts.map (List.take n)) := by
  unfold mergeAtomicValueObserved
  rw [← List.map_take,List.take_range]
  have levels := take_height ts n 0
  simp only [Nat.min_zero] at levels
  dsimp only at levels ⊢
  unfold height at levels
  rw [levels]
  apply List.map_congr_left
  intro i mem
  have hi : i < n := by have := List.mem_range.mp mem; omega
  simp only [List.zipIdx_map,List.flatMap_map,List.getD_eq_getElem?_getD]
  apply congrArg (fun g => ts.zipIdx.flatMap g)
  funext ⟨t,k⟩
  simp [List.getElem?_take_of_lt hi]

private theorem take_table (m : RawMolecule) (f big : Nat) (le : f ≤ big) (v : CanonicalBranchNode) :
    (table m big v).take (f+1) = table m f v := by
  induction f generalizing big v with
  | zero => cases big <;> rfl
  | succ f ih =>
    cases big with
    | zero => omega
    | succ big =>
      change _ :: (mergeAtomicValueObserved (((m.canonicalChildren v).map (table m big)).insertionSort before)).take (f+1) =
        _ :: mergeAtomicValueObserved (((m.canonicalChildren v).map (table m f)).insertionSort before)
      congr 1
      rw [take_merge,take_sort,List.map_map]
      have children := List.map_congr_left (l := m.canonicalChildren v)
        (fun w _ => ih big (by omega) w)
      simp only [Function.comp_def,children]

private def weight (t : Table) := (t.map List.length).sum

private theorem merge_weight (ts : List Table) :
    weight (mergeAtomicValueObserved ts) = (ts.map weight).sum := by
  unfold weight mergeAtomicValueObserved
  simp only [List.map_map,Function.comp_def,List.length_flatMap,prefixCanonicalAtomicValueLayer,
    List.length_map]
  have atDepth (d : Nat) := sum_map_zipIdx_fst (fun t : Table => (t.getD d []).length) ts 0
  simp_rw [atDepth]
  rw [sum_comm_nat]
  congr 1
  apply List.map_congr_left
  intro t ht
  apply sum_range_getD_length
  simpa [List.foldl_map] using le_foldl_max_of_mem (ts.map List.length) 0 t.length
    (List.mem_map_of_mem ht)

private theorem table_count (m : RawMolecule) (fuel : Nat) (v : CanonicalBranchNode) :
    weight (table m fuel v) = count m fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ f ih =>
    let cs := (m.canonicalChildren v).map (table m f)
    change 1 + weight (mergeAtomicValueObserved (cs.insertionSort before)) = _
    rw [merge_weight,((List.perm_insertionSort before cs).map weight).sum_eq]
    simp [count,cs,List.map_map,Function.comp_def,ih]

private theorem truncated_tie {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (older extra : List Nat) (p v f : Nat) (fresh : v ∉ extra) :
    table m f (tip v p older) = table m f (tip v p (older ++ extra)) ↔
      changes m older extra p v f = false := by
  by_cases ordinary : older ≠ [] ∨ m.isTrigonalPyramidalOxidoRootEdge p v = false ∨ extra = []
  · obtain ⟨_,same,copy⟩ := compare_pair f (tip_pair fresh ordinary)
    have off : changes m older extra p v f = exposed m extra f (tip v p older) := by
      rcases ordinary with old | ox | empty
      · simp [changes,old]
      · simp [changes,ox]
      · simp [changes,empty]
    rw [off]
    refine ⟨fun eq => same.mp ?_,copy⟩
    rw [← table_count,← table_count,eq]
  · push_neg at ordinary
    obtain ⟨rfl,ox,ne⟩ := ordinary
    have ox' : m.isTrigonalPyramidalOxidoRootEdge p v = true := by simpa using ox
    cases extra with
    | nil => contradiction
    | cons j tail =>
      cases f with
      | zero => simp [changes,exposed,table,tip,value,canonicalRule1aLabelAuthoritative?]
      | succ f =>
        simp [changes,ox']
        intro eq
        have widths := congrArg (fun t : Table => (t.getD 1 []).length) eq
        simp only [sphere_two] at widths
        have plus := oxido_width m well unique p v j tail ox'
        omega

/-- One physical shortest-distance search predicts equality through *each
prefix of the fully sorted production tables*. The shorter observations
do not require a separate successful truncated key build. -/
theorem full_table_prefix_iff {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (older extra : List Nat) (p v : Nat) (fresh : v ∉ extra) (incoming : 0 < m.bondOrder v p)
    (obsL obsR : CanonicalBranchNode → Option Nat) (big f : Nat)
    (withinBuild : f ≤ big) (budget : f ≤ m.atomCount+1) {x y : CanonicalBranchKey}
    (hx : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obsL big (tip v p older) = some x)
    (hy : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obsR big (tip v p (older ++ extra)) = some y) :
    (mapCanonicalAtomicLayers x.rule1a).take (f+1) ≠ (mapCanonicalAtomicLayers y.rule1a).take (f+1) ↔
      ∃ s, firstSphere? m older extra p v = some s ∧ s ≤ f+1 := by
  change (project x).take _ ≠ (project y).take _ ↔ _
  rw [(key_data _ _ _ _ _ hx).1,(key_data _ _ _ _ _ hy).1,take_table _ _ _ withinBuild,
    take_table _ _ _ withinBuild,ne_eq,truncated_tie well unique older extra p v f fresh,
    Bool.not_eq_false]
  exact firstSphere_spec well unique older extra p v f fresh incoming budget

open private raw_tip from TetraStereo.Engine.RingCorePrefix

/-- On complete production ligand reads, the first different sphere can be
found directly from the written graph for any additional core prefix. -/
theorem arm_first_sphere {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (leading shared : List Nat) (p v : Nat) (incoming : 0 < m.bondOrder v p)
    {x y : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some x)
    (hy : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some y)
    (f : Nat) (budget : f ≤ m.atomCount+1) :
    (mapCanonicalAtomicLayers x.rule1a).take (f+1) ≠ (mapCanonicalAtomicLayers y.rule1a).take (f+1) ↔
      ∃ s, firstSphere? m shared.reverse leading.reverse p v = some s ∧ s ≤ f+1 := by
  obtain ⟨bx,_⟩ := raw_tip shared hx
  obtain ⟨by',absent⟩ := raw_tip (leading ++ shared) hy
  rw [List.reverse_append] at by'
  exact full_table_prefix_iff well unique _ _ _ _
    (by simpa using (fun h => absent (List.mem_append_left _ h) : v ∉ leading))
    incoming _ _ _ _ budget budget bx by'

private theorem strict_take {α : Type} (cmp : α → α → Ordering) (n : Nat) (xs ys : List α)
    (strict : (xs.take n).compareLex cmp (ys.take n) ≠ .eq) :
    xs.compareLex cmp ys = (xs.take n).compareLex cmp (ys.take n) := by
  induction n generalizing xs ys with
  | zero => exact False.elim (strict rfl)
  | succ n ih =>
    cases xs <;> cases ys <;> try rfl
    rename_i x xs y ys
    cases ord : cmp x y <;> simp [List.compareLex,ord] at strict ⊢
    exact ih _ _ strict

/-- If two competing ligands have a strict order before either reaches its
first sensitive sphere, both full core histories give that very order. -/
theorem priority_before_return {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (leading shared : List Nat) (p a b f : Nat) (budget : f ≤ m.atomCount+1)
    (ba : 0 < m.bondOrder a p) (bb : 0 < m.bondOrder b p)
    {x y u v : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m (shared ++ [p]) a = some x)
    (hy : RingEndocyclicClosure.armKey? m (shared ++ [p]) b = some y)
    (hu : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) a = some u)
    (hv : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) b = some v)
    (safeA : ∀ s, firstSphere? m shared.reverse leading.reverse p a = some s → f+1 < s)
    (safeB : ∀ s, firstSphere? m shared.reverse leading.reverse p b = some s → f+1 < s)
    (o : Ordering) (early : compareTable ((mapCanonicalAtomicLayers x.rule1a).take (f+1))
      ((mapCanonicalAtomicLayers y.rule1a).take (f+1)) = o) (strict : o ≠ .eq) :
    RingEndocyclicClosure.rule1a x y = o ∧ RingEndocyclicClosure.rule1a u v = o := by
  have keep {t z : Table} {v : Nat}
      (proof : t.take (f+1) ≠ z.take (f+1) ↔ ∃ s, firstSphere? m shared.reverse leading.reverse p v =
        some s ∧ s ≤ f+1)
      (safe : ∀ s, firstSphere? m shared.reverse leading.reverse p v = some s → f+1 < s) :
      t.take (f+1) = z.take (f+1) := by
    by_contra ne
    obtain ⟨s,hit,small⟩ := proof.mp ne
    exact (Nat.not_lt_of_ge small) (safe s hit)
  have eqA := keep (arm_first_sphere well unique leading shared p a ba hx hu f budget) safeA
  have eqB := keep (arm_first_sphere well unique leading shared p b bb hy hv f budget) safeB
  have decide_order (t z : CanonicalBranchKey)
      (prefixOrder : compareTable ((mapCanonicalAtomicLayers t.rule1a).take (f+1))
        ((mapCanonicalAtomicLayers z.rule1a).take (f+1)) = o) :
      RingEndocyclicClosure.rule1a t z = o := by
    rw [RingEndocyclicClosure.rule1a,← compare_projection]
    exact (strict_take _ (f+1) _ _ (fun h => strict (prefixOrder.symm.trans h))).trans prefixOrder
  exact ⟨decide_order _ _ early,decide_order _ _ (eqA ▸ eqB ▸ early)⟩

/-- A simple, in-bounds bonded route on the constitutional domain supplies
both complete keys. The single graph search then predicts every prefix of
their full rational Rule 1a tables. -/
theorem path_first_sphere {m : RawMolecule} (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (leading shared : List Nat) (p v : Nat)
    (simple : (leading ++ (shared ++ [p,v])).Nodup)
    (bound : ∀ a ∈ leading ++ (shared ++ [p,v]), a < m.atomCount)
    (edges : (leading ++ (shared ++ [p,v])).IsChain (fun a b => 0 < m.bondOrder a b)) :
    ∃ x y, RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some x ∧
      RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some y ∧
      ∀ f ≤ m.atomCount+1,
        ((mapCanonicalAtomicLayers x.rule1a).take (f+1) ≠ (mapCanonicalAtomicLayers y.rule1a).take (f+1) ↔
          ∃ s, firstSphere? m shared.reverse leading.reverse p v = some s ∧ s ≤ f+1) := by
  obtain ⟨x,y,hx,hy,_⟩ := path_prefix_iff admit valence matching leading shared p v simple bound edges
  have incoming : 0 < m.bondOrder v p := by
    rw [bondOrder_symm]
    exact (List.isChain_cons_cons.mp edges.right_of_append.right_of_append).1
  exact ⟨x,y,hx,hy,arm_first_sphere admit.1 admit.2 leading shared p v incoming hx hy⟩

end TetraStereo.Engine.RingCoreDistance
assert_kernel_only TetraStereo.Engine.RingCoreDistance.firstSphere_spec
assert_kernel_only TetraStereo.Engine.RingCoreDistance.full_table_prefix_iff
assert_kernel_only TetraStereo.Engine.RingCoreDistance.arm_first_sphere
assert_kernel_only TetraStereo.Engine.RingCoreDistance.priority_before_return
assert_kernel_only TetraStereo.Engine.RingCoreDistance.path_first_sphere
