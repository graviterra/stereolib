import TetraStereo.Engine.RingConstitutionalBoundary
import TetraStereo.OneCenter.LocalizedCumulativeChildShapeRecovery

/-! Exact Rule 1a visibility of additional ancestry before a stereogenic core. -/
namespace TetraStereo.Engine.RingCorePrefix
open OneCenter RawMolecule RingRationalLigand RingEndocyclicCoreCut
open RawLocalizedActualConstructedKeyTransport
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private project singleton stack assemble_projection root_projection from TetraStereo.Engine.RingRationalLigand
open private plain from TetraStereo.Engine.RingConstitutionalBoundary

/-- True when an extra ancestor would terminate a real occurrence with a
visible child. Depth zero observes only the current atom. -/
def exposed (m : RawMolecule) (extra : List Nat) : Nat → CanonicalBranchNode → Bool
  | 0, _ => false
  | fuel+1, n =>
    if m.canonicalTerminal n then false
    else extra.contains n.atom || (m.canonicalChildren n).any (exposed m extra fuel)

/-- Exact rational tables for successful keys are determined by the
occurrence labels and subtrees. Input order and subsequent rules may
permute siblings only within a tied rational projection. -/
private def value (m : RawMolecule) (n : CanonicalBranchNode) : ℚ :=
  ((m.canonicalRule1aLabelAuthoritative? n).map canonicalLabelValue).getD 0

private def table (m : RawMolecule) : Nat → CanonicalBranchNode → Table
  | 0,n => singleton (value m n)
  | f+1,n => stack (value m n) ((m.canonicalChildren n).map (table m f))

private def count (m : RawMolecule) : Nat → CanonicalBranchNode → Nat
  | 0,_ => 1
  | f+1,n => 1 + ((m.canonicalChildren n).map (count m f)).sum

private theorem leaf_nil {m : RawMolecule} {n : CanonicalBranchNode} (h : n.forcedLeaf = true) :
    m.canonicalChildren n = [] := by simp [canonicalChildren,h]

private theorem terminal_iff (m : RawMolecule) (n : CanonicalBranchNode) :
    m.canonicalTerminal n = true ↔ m.canonicalChildren n = [] := by
  cases h : n.forcedLeaf <;> simp [canonicalTerminal,h,leaf_nil]

private theorem root_data {m : RawMolecule} {obs : CanonicalBranchNode → Option Nat}
    {n : CanonicalBranchNode} {b k}
    (ok : m.canonicalRootKeyAuthoritativeWithRule1b? obs n b = some k) :
    project k = singleton (value m n) ∧ k.nodeCount = 1 := by
  obtain ⟨z,read,eq⟩ := root_projection ok
  refine ⟨by simpa [value,read] using eq,?_⟩
  cases a : m.canonicalRule1aLabelAuthoritative? n <;> cases d : obs n <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,a,d] at ok
  subst k
  rfl

private theorem map_data {α β γ : Type} {f : α → Option β} (g : β → γ) (t : α → γ)
    (step : ∀ a b, f a = some b → g b = t a) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) : ys.map g = xs.map t := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    cases a : f x <;> cases b : xs.mapM f <;> simp [List.mapM_cons,a,b] at ok
    subst ys
    simp [step _ _ a,ih _ b]

private theorem key_data (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat)
    (fuel : Nat) (n : CanonicalBranchNode) (k : CanonicalBranchKey)
    (ok : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel n = some k) :
    project k = table m fuel n ∧ k.nodeCount = count m fuel n := by
  induction fuel generalizing n k with
  | zero => exact root_data ok
  | succ f ih =>
    rw [buildCanonicalBranchKeyAuthoritativeWithRule1b] at ok
    split at ok
    · rename_i h
      simpa [table,count,(terminal_iff _ _).mp h,stack] using root_data ok
    · dsimp only at ok
      split at ok
      · contradiction
      obtain ⟨ks,hks,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨sorted,hs,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨r,hr,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have tabs := map_data project (table m f) (fun a b h => (ih a b h).1) _ _ hks
      have mass := map_data _ (count m f) (fun a b h => (ih a b h).2) _ _ hks
      have order := sorted_projection hs (List.Perm.of_eq tabs.symm)
      have head := root_data hr
      simp only [assemble_projection,head.1,table,stack,order,assembleCanonicalBranchKey_nodeCount,
        head.2,count,sum_nodeCount_eq_of_perm (sortCanonicalKeys?_perm _ _ hs),mass,and_self]

/-- Once the expansion is past the initial oxido-edge exception, adding
older ancestors changes only where returns terminate. -/
private structure Pair (m : RawMolecule) (extra : List Nat) (l r : CanonicalBranchNode) : Prop where
  atom : l.atom = r.atom
  parent : l.parent = r.parent
  history : r.history = l.history ++ extra
  seen : r.forcedLeaf = (l.forcedLeaf || extra.contains l.atom)
  label : value m l = value m r
  depth : 2 ≤ l.history.length
  orders : ∀ w, m.canonicalBondOrder l w = m.canonicalBondOrder r w

private theorem Pair.seeds {m extra l r} (h : Pair m extra l r) :
    m.canonicalChildCopies l = m.canonicalChildCopies r := by
  simp only [canonicalChildCopies,h.orders,h.atom,h.parent]

private theorem Pair.child_pair {m extra l r} (h : Pair m extra l r) (s : Nat × Nat) :
    Pair m extra (child l s) (child r s) := by
  have longL : 3 ≤ (child l s).history.length := by simp [child]; have := h.depth; omega
  have longR : 3 ≤ (child r s).history.length := by simp [child,h.history]; have := h.depth; omega
  refine ⟨rfl,h.atom,by simp [child,h.history],?_,?_,by omega,fun w => ?_⟩
  · by_cases copy : s.2 = 0 <;> by_cases old : s.1 ∈ l.history <;> by_cases hit : s.1 ∈ extra <;>
      simp [child,CanonicalBranchNode.forcedLeaf,copy,old,hit,h.history]
  · by_cases copy : s.2 = 0 <;> by_cases old : s.1 ∈ l.history <;> by_cases hit : s.1 ∈ extra <;>
      simp [value,child,canonicalRule1aLabelAuthoritative?,copy,old,hit,h.history,h.atom]
  · rw [plain longL,plain longR]
    rfl

private theorem sum_eq_iff {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum ∧
    ((xs.map f).sum = (xs.map g).sum ↔ ∀ x ∈ xs, f x = g x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨bound,eqv⟩ := ih (fun y hy => le y (by simp [hy]))
    have hx := le x (by simp)
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← eqv]
    omega

private theorem count_pos (m : RawMolecule) (fuel : Nat) (n : CanonicalBranchNode) :
    0 < count m fuel n := by cases fuel <;> simp [count]

private theorem compare_pair {m extra} (fuel : Nat) {l r} (h : Pair m extra l r) :
    count m fuel r ≤ count m fuel l ∧
    (count m fuel r = count m fuel l ↔ exposed m extra fuel l = false) ∧
    (exposed m extra fuel l = false → table m fuel l = table m fuel r) := by
  induction fuel generalizing l r with
  | zero => simp [count,exposed,table,h.label]
  | succ f ih =>
    by_cases leaf : l.forcedLeaf = true
    · have leafR : r.forcedLeaf = true := by simp [h.seen,leaf]
      simp [count,table,exposed,leaf_nil leaf,leaf_nil leafR,h.label,canonicalTerminal,leaf]
    by_cases hit : l.atom ∈ extra
    · have leafR : r.forcedLeaf = true := by simp [h.seen,hit]
      cases cs : m.canonicalChildren l with
      | nil => simp [count,table,exposed,leaf_nil leafR,cs,h.label,canonicalTerminal]
      | cons c cs =>
        have pos := count_pos m f c
        simp [count,table,exposed,leaf_nil leafR,cs,canonicalTerminal,leaf,hit]
        omega
    · have live : l.forcedLeaf = false := Bool.eq_false_iff.mpr leaf
      have liveR : r.forcedLeaf = false := by simp [h.seen,live,hit]
      have hidden : exposed m extra (f+1) l = false ↔
          ∀ s ∈ m.canonicalChildCopies l, exposed m extra f (child l s) = false := by
        cases seeds : m.canonicalChildCopies l <;>
          simp [exposed,canonicalTerminal,live,expand m l live,seeds,hit,List.any_eq_false]
      have sizes := sum_eq_iff (m.canonicalChildCopies l)
        (fun s => count m f (child r s)) (fun s => count m f (child l s))
        (fun s _ => (ih (h.child_pair s)).1)
      simp only [count,table,expand m l live,expand m r liveR,← h.seeds,List.map_map,
        Function.comp_def,Nat.add_le_add_iff_left,Nat.add_right_inj,h.label,hidden]
      refine ⟨sizes.1,sizes.2.trans ?_,?_⟩
      · simp only [(ih (h.child_pair _)).2.1]
      · intro noHit
        congr 1
        exact List.map_congr_left fun s hs => (ih (h.child_pair s)).2.2 (noHit s hs)

def tip (v p : Nat) (older : List Nat) : CanonicalBranchNode :=
  ⟨v,p,v::p::older,.realAtom⟩

private theorem tip_pair {m : RawMolecule} {extra older : List Nat} {v p : Nat}
    (fresh : v ∉ extra)
    (edge : older ≠ [] ∨ m.isTrigonalPyramidalOxidoRootEdge p v = false ∨ extra = []) :
    Pair m extra (tip v p older) (tip v p (older ++ extra)) := by
  refine ⟨rfl,rfl,rfl,by simp [tip,CanonicalBranchNode.forcedLeaf,fresh],rfl,by simp [tip],?_⟩
  intro w
  cases older with
  | cons x xs => rfl
  | nil =>
    rcases edge with bad | ordinary | rfl
    · contradiction
    · cases extra <;> simp [tip,canonicalBondOrder,ordinary]
    · rfl

/-- For any additional previsited atoms behind an exterior ligand's core,
the production Rule 1a comparison of the *same ligand* ties precisely when
no newly blocked return has an observable child. The only special entry
edge is an oxido ligand immediately attached to a pyramidal P/S root. -/
theorem rule1a_tie_iff {m : RawMolecule} (older extra : List Nat) (p v fuel : Nat)
    (fresh : v ∉ extra)
    (edge : older ≠ [] ∨ m.isTrigonalPyramidalOxidoRootEdge p v = false ∨ extra = [])
    (obsL obsR : CanonicalBranchNode → Option Nat) {x y : CanonicalBranchKey}
    (left : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obsL fuel (tip v p older) = some x)
    (right : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obsR fuel (tip v p (older ++ extra)) = some y) :
    RingEndocyclicClosure.rule1a x y = .eq ↔ exposed m extra fuel (tip v p older) = false := by
  obtain ⟨xl,xc⟩ := key_data _ _ _ _ _ left
  obtain ⟨yl,yc⟩ := key_data _ _ _ _ _ right
  obtain ⟨_,same,copies⟩ := compare_pair fuel (tip_pair fresh edge)
  change compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a = _ ↔ _
  rw [← compare_projection,compareTable,compareSparseCanonicalLayers_rat_eq_iff]
  constructor
  · intro eq
    apply same.mp
    rw [← xc,← yc,nodeCount_eq_sum,nodeCount_eq_sum]
    have lengths := congrArg (fun (t : Table) => (t.map List.length).sum) eq
    simpa [mapCanonicalAtomicLayers,List.map_map,Function.comp_def] using lengths.symm
  · intro hidden
    exact xl.trans ((copies hidden).trans yl.symm)

open private getD_zero_map_range le_foldl_max length_zipIdx_flatMap_of_singleton from
  TetraStereo.OneCenter.LocalizedCumulativeChildShapeRecovery

private theorem sphere_two (m : RawMolecule) (f : Nat) (n : CanonicalBranchNode) :
    ((table m (f+1) n).getD 1 []).length = (m.canonicalChildren n).length := by
  let ts := ((m.canonicalChildren n).map (table m f)).insertionSort
    (fun a b : Table => (compareTable a b).isGE = true)
  have perm : ts.Perm ((m.canonicalChildren n).map (table m f)) := List.perm_insertionSort _ _
  have len : ts.length = (m.canonicalChildren n).length := by simpa using perm.length_eq
  change ((mergeAtomicValueObserved ts).getD 0 []).length = _
  rw [← len]
  have root (t : Table) (ht : t ∈ ts) : (t.getD 0 []).length = 1 := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp ht)
    cases f <;> rfl
  generalize hts : ts = xs at root ⊢
  cases xs with
  | nil => rfl
  | cons t ts =>
    have nz : 0 < t.length := by
      have h := root t (by simp)
      cases t <;> simp_all
    have positive : 0 < (t::ts).foldl (fun acc (v : Table) => max acc v.length) 0 :=
      Nat.lt_of_lt_of_le nz (by simpa using le_foldl_max (fun v : Table => v.length) ts t.length)
    rw [mergeAtomicValueObserved,getD_zero_map_range positive]
    apply length_zipIdx_flatMap_of_singleton
    intro c hc i
    simpa [prefixCanonicalAtomicValueLayer] using root c hc

/-- The extended oxido entry restores exactly the missing parent π copy.
All other atom/copy-index pairs retain their multiplicities. -/
theorem oxido_child_copies (m : RawMolecule) (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (p v j : Nat) (tail : List Nat) (ox : m.isTrigonalPyramidalOxidoRootEdge p v = true) :
    (m.canonicalChildCopies (tip v p (j::tail))).Perm
      ((p,1) :: m.canonicalChildCopies (tip v p [])) := by
  have doubleBond : m.bondOrder v p = 2 := by
    rw [bondOrder_symm]
    unfold isTrigonalPyramidalOxidoRootEdge at ox
    split at ox <;> simp_all
  let l := tip v p []
  let r := tip v p (j::tail)
  let xs := m.canonicalChildCopies l
  let ys := m.canonicalChildCopies r
  have leftMem (w i : Nat) : (w,i) ∈ xs ↔
      0 < m.bondOrder v w ∧ i < (if w = p then 1 else m.bondOrder v w) ∧ ¬(w = p ∧ i = 0) := by
    simp [xs,l,canonicalChildCopies_eq_filter_seed _ _ unique,mem_canonicalSeedCopies_iff _ _ well,
      tip,canonicalBondOrder,ox,and_assoc]
    tauto
  have rightMem (w i : Nat) : (w,i) ∈ ys ↔
      0 < m.bondOrder v w ∧ i < m.bondOrder v w ∧ ¬(w = p ∧ i = 0) := by
    simp [ys,r,canonicalChildCopies_eq_filter_seed _ _ unique,mem_canonicalSeedCopies_iff _ _ well,
      tip,canonicalBondOrder,and_assoc]
    tauto
  have sets : ys.toFinset = insert (p,1) xs.toFinset := by
    ext ⟨w,i⟩
    simp only [List.mem_toFinset,Finset.mem_insert,Prod.mk.injEq,leftMem,rightMem]
    by_cases hw : w = p
    · subst w; simp [doubleBond]; omega
    · simp [hw]
  have absent : (p,1) ∉ xs.toFinset := by simp [leftMem]
  have nd (n : CanonicalBranchNode) : (m.canonicalChildCopies n).Nodup := by
    rw [canonicalChildCopies_eq_filter_seed _ _ unique]
    exact (canonicalSeedCopies_nodup _ _ unique).filter _
  apply (List.perm_ext_iff_of_nodup (nd r) (List.nodup_cons.mpr ⟨by simpa using absent,nd l⟩)).mpr
  intro a
  simpa only [List.mem_toFinset,Finset.mem_insert,List.mem_cons] using (Finset.ext_iff.mp sets a)

private theorem oxido_width (m : RawMolecule) (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (p v j : Nat) (tail : List Nat) (ox : m.isTrigonalPyramidalOxidoRootEdge p v = true) :
    (m.canonicalChildren (tip v p (j::tail))).length =
      (m.canonicalChildren (tip v p [])).length + 1 := by
  have same := (oxido_child_copies m well unique p v j tail ox).length_eq
  simpa [expand m (tip v p []) rfl,expand m (tip v p (j::tail)) rfl] using same

/-- All reasons for an extended core history to alter Rule 1a. At a
one-atom P/S root with a written oxido double bond, adding any ancestor
restores one immediate π copy. This is visible starting at sphere II,
regardless of what may be pruned at greater depth. -/
def changes (m : RawMolecule) (older extra : List Nat) (p v fuel : Nat) : Bool :=
  (fuel != 0 && older.isEmpty && !extra.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v) ||
    exposed m extra fuel (tip v p older)

/-- Exact criterion for ordinary entries and the pyramidal oxido exception.
The two Rule 1b observers may differ. -/
theorem changes_iff {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (older extra : List Nat) (p v fuel : Nat) (fresh : v ∉ extra)
    (obsL obsR : CanonicalBranchNode → Option Nat) {x y : CanonicalBranchKey}
    (left : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obsL fuel (tip v p older) = some x)
    (right : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obsR fuel (tip v p (older ++ extra)) = some y) :
    RingEndocyclicClosure.rule1a x y = .eq ↔ changes m older extra p v fuel = false := by
  by_cases ordinary : older ≠ [] ∨ m.isTrigonalPyramidalOxidoRootEdge p v = false ∨ extra = []
  · rw [rule1a_tie_iff older extra p v fuel fresh ordinary _ _ left right]
    rcases ordinary with old | ox | empty
    · simp [changes,old]
    · simp [changes,ox]
    · simp [changes,empty]
  · push_neg at ordinary
    obtain ⟨rfl,ox,nonempty⟩ := ordinary
    have ox' : m.isTrigonalPyramidalOxidoRootEdge p v = true := by simpa using ox
    cases extra with
    | nil => contradiction
    | cons j tail =>
      change compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a = _ ↔ _
      rw [← compare_projection,compareTable,compareSparseCanonicalLayers_rat_eq_iff]
      change project x = project y ↔ _
      rw [(key_data _ _ _ _ _ left).1,(key_data _ _ _ _ _ right).1]
      cases fuel with
      | zero => simp [changes,exposed,table,tip,value,canonicalRule1aLabelAuthoritative?]
      | succ f =>
        simp [changes,ox']
        intro tabs
        have widths := congrArg (fun t : Table => (t.getD 1 []).length) tabs
        simp only [sphere_two] at widths
        have plus := oxido_width m well unique p v j tail ox'
        omega

open private reached_one reached_two from TetraStereo.Engine.RingEndocyclicClosure

/-- The same criterion on both complete keys returned by the production arm
reader. Only the actual ligand's entry bond is tested for the oxido exception. -/
theorem alkene_arm_iff {m : RawMolecule} {p q a : Nat} (other : a ≠ q)
    (edge : m.isTrigonalPyramidalOxidoRootEdge p a = false) {x y : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m [p] a = some x)
    (hy : RingEndocyclicClosure.armKey? m [q,p] a = some y) :
    RingEndocyclicClosure.rule1a x y = .eq ↔ exposed m [q] (m.atomCount+1) (canonicalRoot p a) = false := by
  obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨kx,bx,returned⟩ := Option.bind_eq_some_iff.mp rest
  cases b : kx.complete <;> simp [b] at returned
  subst x
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨ky,by',returned⟩ := Option.bind_eq_some_iff.mp rest
  cases b : ky.complete <;> simp [b] at returned
  subst y
  rw [reached_one hl] at bx
  rw [reached_two hr] at by'
  exact rule1a_tie_iff [] [q] p a _ (by simpa using other) (.inr (.inl edge)) _ _ bx by'

open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private built_tip RingConstitutionalBoundary.tip from TetraStereo.Engine.RingConstitutionalBoundary

private theorem raw_tip {m : RawMolecule} {p v : Nat} (leading : List Nat) {k : CanonicalBranchKey}
    (ok : RingEndocyclicClosure.armKey? m (leading ++ [p]) v = some k) :
    m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation (m.atomCount+1)
      (tip v p leading.reverse) = some k ∧ v ∉ leading := by
  cases leading with
  | nil =>
    obtain ⟨n,sel,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨key,built,returned⟩ := Option.bind_eq_some_iff.mp rest
    cases b : key.complete <;> simp [b] at returned
    subst k
    rw [reached_one sel] at built
    exact ⟨built,by simp⟩
  | cons root middle =>
    let route : RingConstitutionalBoundary.Route := ⟨root,middle,p⟩
    have key := built_tip route ok
    have located := (Option.bind_eq_some_iff.mp ok).choose_spec.1
    have dom := (RingArmPathDomain.occurrence_domain m root (middle ++ [p,v])).mp
      ⟨_,by simpa [List.append_assoc] using located⟩
    have simple : ((root::middle) ++ [p,v]).Nodup := dom.2.1
    refine ⟨?_,fun h => simple.disjoint h (by simp : v ∈ [p,v])⟩
    simpa [route,RingConstitutionalBoundary.Route.atoms,
      RingConstitutionalBoundary.tip,tip] using key

/-- Two successful complete production arms with the same core suffix.
Both inputs are in ordinary traversal order. No separate simplicity,
freshness, elemental or valence assumptions on their ligands are needed. -/
theorem arm_prefix_iff {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    (leading shared : List Nat) (p v : Nat) {x y : CanonicalBranchKey}
    (hx : RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some x)
    (hy : RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some y) :
    RingEndocyclicClosure.rule1a x y = .eq ↔
      changes m shared.reverse leading.reverse p v (m.atomCount+1) = false := by
  obtain ⟨bx,_⟩ := raw_tip shared hx
  obtain ⟨by',absent⟩ := raw_tip (leading ++ shared) hy
  rw [List.reverse_append] at by'
  exact changes_iff well unique _ _ _ _ _ (by simpa using (fun h => absent (List.mem_append_left _ h) : v ∉ leading))
    _ _ bx by'

private theorem path_key {m : RawMolecule} (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (earlier : List Nat) (p v : Nat) (simple : (earlier ++ [p,v]).Nodup)
    (bound : ∀ a ∈ earlier ++ [p,v], a < m.atomCount)
    (edges : (earlier ++ [p,v]).IsChain (fun a b => 0 < m.bondOrder a b)) :
    ∃ k, RingEndocyclicClosure.armKey? m (earlier ++ [p]) v = some k := by
  cases earlier with
  | nil =>
    apply (RingArmPathDomain.arm_key_domain admit valence matching p [] v).mpr
    exact ⟨bound p (by simp),simple,edges⟩
  | cons root mid =>
    apply (RingArmPathDomain.arm_key_domain admit valence matching root (mid ++ [p]) v).mpr
    exact ⟨bound root (by simp),by simpa [List.append_assoc] using simple,
      by simpa [List.append_assoc] using edges⟩

/-- On the established constitutional domain a single simple bonded route
guarantees both complete keys and decides exactly when their Rule 1a tables
tie. The shorter core may be any nonempty suffix of the longer one. -/
theorem path_prefix_iff {m : RawMolecule} (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (leading shared : List Nat) (p v : Nat)
    (simple : (leading ++ (shared ++ [p,v])).Nodup)
    (bound : ∀ a ∈ leading ++ (shared ++ [p,v]), a < m.atomCount)
    (edges : (leading ++ (shared ++ [p,v])).IsChain (fun a b => 0 < m.bondOrder a b)) :
    ∃ x y, RingEndocyclicClosure.armKey? m (shared ++ [p]) v = some x ∧
      RingEndocyclicClosure.armKey? m ((leading ++ shared) ++ [p]) v = some y ∧
      (RingEndocyclicClosure.rule1a x y = .eq ↔
        changes m shared.reverse leading.reverse p v (m.atomCount+1) = false) := by
  obtain ⟨x,hx⟩ := path_key admit valence matching shared p v (List.nodup_append.mp simple).2.1
    (fun a ha => bound a (List.mem_append_right _ ha)) edges.right_of_append
  obtain ⟨y,hy⟩ := path_key admit valence matching (leading ++ shared) p v
    (by simpa [List.append_assoc] using simple) (by simpa [List.append_assoc] using bound)
    (by simpa [List.append_assoc] using edges)
  exact ⟨x,y,hx,hy,arm_prefix_iff admit.1 admit.2 leading shared p v hx hy⟩

end TetraStereo.Engine.RingCorePrefix
assert_kernel_only TetraStereo.Engine.RingCorePrefix.rule1a_tie_iff
assert_kernel_only TetraStereo.Engine.RingCorePrefix.alkene_arm_iff
assert_kernel_only TetraStereo.Engine.RingCorePrefix.changes_iff
assert_kernel_only TetraStereo.Engine.RingCorePrefix.arm_prefix_iff
assert_kernel_only TetraStereo.Engine.RingCorePrefix.path_prefix_iff
