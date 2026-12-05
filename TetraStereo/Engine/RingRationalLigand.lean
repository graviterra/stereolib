import TetraStereo.OneCenter.CanonicalRule3SortInvariance
import TetraStereo.Engine.RingEndocyclicClosure
import TetraStereo.OneCenter.RawLocalizedActualConstructedKeyTransport
import TetraStereo.OneCenter.RawLocalizedChildCopyTransport
import TetraStereo.OneCenter.ExplicitHydrogenDoubleBondEndpointCount

/-! The full rational Rule 1a projection of a ligand beyond a stereogenic core. -/
namespace TetraStereo.Engine.RingRationalLigand
open OneCenter RawMolecule
open private rule1aValueCompareTrans from TetraStereo.OneCenter.CanonicalRule3Hierarchy
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private reached_two from TetraStereo.Engine.RingEndocyclicClosure

abbrev Table := List (List (List Nat × ℚ))
def compareTable : Table → Table → Ordering := compareSparseCanonicalLayers compareRule1aValue
private abbrev before (a b : Table) := (compareTable a b).isGE = true
private def project (k : CanonicalBranchKey) := mapCanonicalAtomicLayers k.rule1a

private local instance : Std.TransCmp compareTable := by
  haveI : Std.TransCmp compareRule1aValue := rule1aValueCompareTrans
  unfold compareTable compareSparseCanonicalLayers compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
  infer_instance
private local instance : IsTrans Table before := ⟨fun _ _ _ => Std.TransCmp.isGE_trans (cmp := compareTable)⟩
private local instance : Std.Total before := by
  constructor
  intro a b
  unfold before
  rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := b) (b := a)]
  cases compareTable a b <;> decide
private local instance : Std.Antisymm before := by
  constructor
  intro a b ab ba
  apply (compareSparseCanonicalLayers_rat_eq_iff a b).mp
  apply Ordering.eq_eq_of_isGE_of_isGE_swap ab
  exact Std.OrientedCmp.eq_swap (cmp := compareTable) (a := b) (b := a) ▸ ba

private theorem map_compare {α β : Type} (f : α → β) (a : α → α → Ordering) (b : β → β → Ordering)
    (ok : ∀ x y, b (f x) (f y) = a x y) (xs ys : List α) :
    List.compareLex b (xs.map f) (ys.map f) = List.compareLex a xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => simp only [List.map_cons,List.compareLex_cons_cons,ok,ih]

theorem compare_projection (a b : List (List CanonicalAtomicEntry)) :
    compareTable (mapCanonicalAtomicLayers a) (mapCanonicalAtomicLayers b) =
      compareSparseCanonicalLayers compareCIPAtomicLabel a b := by
  apply map_compare
  intro xs ys
  apply map_compare
  intro x y
  simp only [compareSparseCanonicalEntry,compareLex,Ordering.byKey,canonicalAtomicEntryValue,
    compareCIPAtomicLabel_eq_compare_labelValue]

private theorem insert_order {k : CanonicalBranchKey} {xs out : List CanonicalBranchKey}
    (sorted : xs.Pairwise fun a b => before (project a) (project b))
    (read : insertCanonicalKey? k xs = some out) :
    out.Pairwise fun a b => before (project a) (project b) := by
  induction xs generalizing out with
  | nil => cases read; simp
  | cons a xs ih =>
    have ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    cases dec : compareCanonicalBranchKeys? k a with
    | none => simp [insertCanonicalKey?,dec] at read
    | some o =>
      have refines : compareTable (project k) (project a) = .eq ∨
          compareTable (project k) (project a) = o := by
        unfold project
        rw [compare_projection]
        unfold compareCanonicalBranchKeys? at dec
        split at dec <;> simp_all
      cases o with
      | lt =>
        obtain ⟨ins,atTail,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [insertCanonicalKey?,dec] using read)
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih tail atTail⟩
        intro x mem
        rcases List.mem_cons.mp ((insertCanonicalKey?_perm _ _ _ atTail).mem_iff.mp mem) with rfl | mem
        · unfold before
          rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := project a) (b := project x)]
          rcases refines with h | h <;> rw [h] <;> decide
        · exact first x mem
      | eq | gt =>
        simp only [insertCanonicalKey?,dec,Option.some.injEq] at read
        subst out
        have ge : before (project k) (project a) := by
          rcases refines with h | h <;> simp [before,h]
        exact List.pairwise_cons.mpr ⟨fun x mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ge
          · exact Std.TransCmp.isGE_trans (cmp := compareTable) ge (first x mem),sorted⟩

private theorem sorted_keys {xs out : List CanonicalBranchKey} (read : sortCanonicalKeys? xs = some out) :
    (out.map project).Pairwise before := by
  suffices h : out.Pairwise (fun a b => before (project a) (project b)) from
    h.map project (fun _ _ ge => ge)
  induction xs generalizing out with
  | nil => cases read; simp
  | cons k xs ih =>
    obtain ⟨tail,ok,ins⟩ := Option.bind_eq_some_iff.mp read
    exact insert_order (ih ok) ins

/-- A successful full sibling sort and an independent rational-only sort give
the same sequence of addressed child tables, including arbitrary input
permutations and all lower-rule tie breaks. -/
theorem sorted_projection {xs out : List CanonicalBranchKey} {tables : List Table}
    (read : sortCanonicalKeys? xs = some out) (same : tables.Perm (xs.map project)) :
    tables.insertionSort before = out.map project := by
  apply List.Perm.eq_of_pairwise' (r := before) (List.pairwise_insertionSort _ _) (sorted_keys read)
  exact ((List.perm_insertionSort _ _).trans same).trans (((sortCanonicalKeys?_perm _ _ read).map project).symm)

/-- Physical edge and copy index. Removing index zero on the incoming edge
keeps both positive copies of a triple bond. -/
private def slots (m : RawMolecule) (prev v : Nat) : List (Nat × Nat) :=
  ((m.writtenNeighbors v).flatMap fun a => (List.range (m.bondOrder v a)).map (a, ·)).filter
    (fun step => !(step.1 == prev && step.2 == 0))

private def label? (m : RawMolecule) (prev v : Nat) (piCopy : Bool) : Option ℚ :=
  if piCopy then (m.mancudeRule1aLabelAuthoritative? prev v).map canonicalLabelValue
  else some (m.atomZAt v : ℚ)

private def singleton (z : ℚ) : Table := [[([],z)]]
private def stack (z : ℚ) (ts : List Table) : Table :=
  singleton z ++ mergeAtomicValueObserved (ts.insertionSort before)

/-- A Rule 1a projection computed directly from written neighbours, bond
orders, path-local visits and the authoritative atomic label of each π copy.
Fuel zero retains the current atom just as the truncated production key does. -/
def table? (m : RawMolecule) : Nat → List Nat → Nat → Nat → Bool → Option Table
  | 0,_,prev,v,piCopy => (label? m prev v piCopy).map singleton
  | f+1,seen,prev,v,piCopy => do
    let z ← label? m prev v piCopy
    if piCopy || seen.contains v then return singleton z
    let ts ← (slots m prev v).mapM fun (w,i) => table? m f (v::seen) v w (i != 0)
    return stack z ts

private theorem slots_perm {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (n : CanonicalBranchNode) (bound : n.atom < m.atomCount) (deep : 2 ≤ n.history.tail.length) :
    (slots m n.parent n.atom).Perm (m.canonicalChildCopies n) := by
  have orders (a : Nat) : m.canonicalBondOrder n a = m.bondOrder n.atom a := by
    unfold canonicalBondOrder
    split <;> try rfl
    rename_i eq
    simp [eq] at deep
  have phys := WrittenNeighborExact.at m admit.2 ⟨n.atom,bound⟩
  have neighbours : (m.writtenNeighbors n.atom).Perm (m.canonicalIncidentNeighbors n.atom) := by
    apply (List.perm_ext_iff_of_nodup phys.1 (m.canonicalIncidentNeighbors_nodup _ admit.1.2)).mpr
    intro w
    rw [m.mem_canonicalIncidentNeighbors_iff _ admit.1.1]
    constructor
    · intro h
      exact (phys.2.2 ⟨w,phys.2.1 _ h⟩).mp h
    · intro h
      have range := m.neighbor_lt_atomCount_of_bondOrder_pos admit.1.1 n.atom w
        (by rintro rfl; simp [bondOrder] at h) h
      exact (phys.2.2 ⟨w,range⟩).mpr h
  rw [m.canonicalChildCopies_eq_filter_seed n admit.1.2]
  simpa only [slots,canonicalSeedCopies,orders] using
    (neighbours.flatMap_right (fun a => (List.range (m.bondOrder n.atom a)).map (a, ·))).filter
      (fun s => !(s.1 == n.parent && s.2 == 0))

private theorem project_mapM {α β γ : Type} {f : α → Option β} {g : α → Option γ} (p : β → γ)
    {xs : List α} {ys : List β} (read : xs.mapM f = some ys)
    (step : ∀ a ∈ xs, ∀ b, f a = some b → g a = some (p b)) :
    xs.mapM g = some (ys.map p) := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at read ⊢
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨bs,hbs,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [step a (by simp) b hb,ih hbs (fun a ha => step a (by simp [ha]))]

private theorem root_projection {m : RawMolecule} {n : CanonicalBranchNode} {observe flag k}
    (read : m.canonicalRootKeyAuthoritativeWithRule1b? observe n flag = some k) :
    ∃ z, (m.canonicalRule1aLabelAuthoritative? n).map canonicalLabelValue = some z ∧
      project k = singleton z := by
  obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨d,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨_,by simp [hl],rfl⟩

private theorem assemble_projection (root : CanonicalBranchKey) (kids : List CanonicalBranchKey) :
    project (assembleCanonicalBranchKey root kids) =
      project root ++ mergeAtomicValueObserved (kids.map project) := by
  change (root.rule1a ++ mergeCanonicalAtomicChildren kids).map _ = _
  rw [List.map_append]
  exact congrArg (project root ++ ·) (mapCanonicalAtomicLayers_mergeCanonicalAtomicChildren kids)

private theorem table_of_key {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (observe : CanonicalBranchNode → Option Nat) (fuel : Nat) (n : CanonicalBranchNode)
    (piCopy : Bool) (bound : n.atom < m.atomCount) (deep : 2 ≤ n.history.tail.length)
    (head : n.history = n.atom :: n.history.tail)
    (stop : n.forcedLeaf = (piCopy || n.history.tail.contains n.atom))
    (label : (m.canonicalRule1aLabelAuthoritative? n).map canonicalLabelValue =
      label? m n.parent n.atom piCopy) {k : CanonicalBranchKey}
    (read : m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe fuel n = some k) :
    table? m fuel n.history.tail n.parent n.atom piCopy = some (project k) := by
  induction fuel generalizing n piCopy k with
  | zero =>
    obtain ⟨z,hz,eq⟩ := root_projection read
    simp [table?,← label,hz,eq]
  | succ f ih =>
    have seeds := slots_perm admit n bound deep
    rw [buildCanonicalBranchKeyAuthoritativeWithRule1b] at read
    split at read
    · rename_i terminal
      obtain ⟨z,hz,eq⟩ := root_projection read
      simp only [table?,← label,hz,← stop,eq]
      cases live : n.forcedLeaf with
      | true => rfl
      | false =>
        have empty : m.canonicalChildCopies n = [] := by
          simpa [canonicalTerminal,live,expand m n live] using terminal
        have noSlots := seeds.trans (List.Perm.of_eq empty)
        rw [List.Perm.eq_nil noSlots]
        rfl
    · rename_i nonterminal
      have live : n.forcedLeaf = false := by
        simpa [canonicalTerminal] using (show ¬(n.forcedLeaf = true) from
          fun h => nonterminal (by simp [canonicalTerminal,h]))
      dsimp only at read
      split at read
      · contradiction
      obtain ⟨keys,kids,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨ordered,sorted,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨root,rootRead,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨z,hz,rootEq⟩ := root_projection rootRead
      rw [expand m n live,List.mapM_map] at kids
      let readChild := fun (s : Nat × Nat) => table? m f n.history n.atom s.1 (s.2 != 0)
      have tables : (m.canonicalChildCopies n).mapM readChild = some (keys.map project) := by
        apply project_mapM project kids
        intro ⟨w,i⟩ mem k built
        have seen := seeds.mem_iff.mpr mem
        obtain ⟨a,aw,inside⟩ := List.mem_flatMap.mp (List.mem_filter.mp seen).1
        obtain ⟨_,_,he⟩ := List.mem_map.mp inside
        have wa : a = w := congrArg Prod.fst he
        subst a
        apply ih (child n (w,i)) (i != 0)
        · exact (WrittenNeighborExact.at m admit.2 ⟨n.atom,bound⟩).2.1 w aw
        · change 2 ≤ n.history.length
          simp only [List.length_tail] at deep
          omega
        · rfl
        · by_cases zero : i = 0 <;> by_cases old : w ∈ n.history <;>
            simp [child,CanonicalBranchNode.forcedLeaf,zero,old]
        · by_cases zero : i = 0 <;> by_cases old : w ∈ n.history <;>
            simp [child,canonicalRule1aLabelAuthoritative?,label?,canonicalLabelValue,
              CIPAtomicLabel.effectiveDenominator,zero,old]
        · exact built
      obtain ⟨ts,got,perm⟩ := RawLocalizedActualConstructedKeyTransport.mapM_perm_of_perm
        readChild seeds.symm tables
      have tsEq := sorted_projection sorted perm.symm
      unfold readChild at got
      simp only [table?,← label,hz,← stop,live,Bool.false_eq_true,↓reduceIte,
        ← head,got,stack,assemble_projection,rootEq]
      change some (singleton z ++ mergeAtomicValueObserved _) = _
      rw [tsEq]

/-- Every addressed rational Rule 1a entry agrees at every depth after a
core traversal of length at least two, whenever the production key succeeds. -/
theorem core_history_table {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (observe : CanonicalBranchNode → Option Nat) (fuel : Nat) (core : List Nat) (prev v : Nat)
    (deep : 2 ≤ core.length) (bound : v < m.atomCount) (fresh : v ∉ core)
    {k : CanonicalBranchKey}
    (read : m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe fuel
      ⟨v,prev,v::core,.realAtom⟩ = some k) :
    table? m fuel core prev v false = some (mapCanonicalAtomicLayers k.rule1a) := by
  apply table_of_key admit observe fuel ⟨v,prev,v::core,.realAtom⟩ false bound deep rfl _ _ read
  · simp [CanonicalBranchNode.forcedLeaf,fresh]
  · simp [canonicalRule1aLabelAuthoritative?,label?,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]

/-- The actual completed key of a partner-entered ring-alkene arm. -/
theorem arm_table {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    {far near v : Nat} (bound : v < m.atomCount) (fresh : v ∉ [near,far])
    {k : CanonicalBranchKey} (ok : RingEndocyclicClosure.armKey? m [far,near] v = some k) :
    table? m (m.atomCount+1) [near,far] near v false = some (mapCanonicalAtomicLayers k.rule1a) := by
  obtain ⟨n,located,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨key,built,returned⟩ := Option.bind_eq_some_iff.mp rest
  by_cases complete : key.complete = true
  · simp [complete] at returned
    subst k
    rw [reached_two located] at built
    exact core_history_table admit _ _ [near,far] near v (Nat.le_refl 2) bound fresh built
  · simp [complete] at returned

/-- Rule 1a on two exterior ligands, with both alkene ends initially visited.
A tie is an explicit result. Core admission and geometry are caller inputs. -/
def armOrder? (m : RawMolecule) (far near a b : Nat) : Option Ordering := do
  let x ← table? m (m.atomCount+1) [near,far] near a false
  let y ← table? m (m.atomCount+1) [near,far] near b false
  return compareTable x y

theorem armOrder_eq {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    {far near a b : Nat} (ha : a < m.atomCount) (hb : b < m.atomCount)
    (fa : a ∉ [near,far]) (fb : b ∉ [near,far]) {x y : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m [far,near] a = some x)
    (hy : RingEndocyclicClosure.armKey? m [far,near] b = some y) :
    armOrder? m far near a b = some (RingEndocyclicClosure.rule1a x y) := by
  simp [armOrder?,arm_table admit ha fa hx,arm_table admit hb fb hy,
    compare_projection,RingEndocyclicClosure.rule1a]

end TetraStereo.Engine.RingRationalLigand
assert_kernel_only TetraStereo.Engine.RingRationalLigand.compare_projection
assert_kernel_only TetraStereo.Engine.RingRationalLigand.sorted_projection
assert_kernel_only TetraStereo.Engine.RingRationalLigand.core_history_table
assert_kernel_only TetraStereo.Engine.RingRationalLigand.arm_table
assert_kernel_only TetraStereo.Engine.RingRationalLigand.armOrder_eq
