import TetraStereo.Engine.RingArmPathDomain
import TetraStereo.Examples.CumuleneRingConstitutionalTransport

/-! When the interior of a core traversal is invisible to all constitutional
sequence rules in a specified exterior region. -/
namespace TetraStereo.Engine.RingConstitutionalBoundary
open OneCenter RawMolecule Rule1bRepresentedAtomObservation
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open TetraStereo.Examples.CumuleneRingFamily.KeyExchange
open private obs obs_compare sorted_same assemble_same from TetraStereo.Examples.CumuleneRingConstitutionalTransport
open private child expand realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut
open private entered from TetraStereo.Engine.RingArmPathDomain

/-- The region and every endpoint of a physical edge leaving it. -/
def Touches (m : RawMolecule) (region : Nat → Prop) (a : Nat) : Prop :=
  region a ∨ ∃ p, region p ∧ 0 < m.bondOrder p a

/-- Appending an exterior step only requires the old first occurrence and
the old length. The newly added atom gets that index if it is fresh. -/
private theorem extend_index (w a : Nat) (xs : List Nat) :
    firstNatIndex? w (xs ++ [a]) =
      (firstNatIndex? w xs).or (if w = a then some xs.length else none) := by
  induction xs with
  | nil => by_cases eq : w = a <;> simp [firstNatIndex?,eq,Ne.symm]
  | cons x xs ih =>
    by_cases hit : x = w
    · simp [firstNatIndex?,hit]
    · simp only [List.cons_append,firstNatIndex?,if_neg hit,ih,List.length_cons]
      cases h : firstNatIndex? w xs <;> split <;> rfl

private theorem index_mem {w : Nat} {xs : List Nat} :
    (firstNatIndex? w xs).isSome = true ↔ w ∈ xs := by
  induction xs with
  | nil => simp [firstNatIndex?]
  | cons x xs ih => by_cases eq : x = w <;> simp [firstNatIndex?,eq,ih,Ne.symm]

private structure Related (m : RawMolecule) (region : Nat → Prop) (l r : CanonicalBranchNode) : Prop where
  atom : l.atom = r.atom
  parent : l.parent = r.parent
  tag : l.provenance = r.provenance
  length : l.history.length = r.history.length
  deep : 3 ≤ l.history.length
  near : Touches m region l.atom
  live : l.forcedLeaf = false → region l.atom
  closed : ∀ p, region p → ∀ a, 0 < m.bondOrder p a → ¬ region a → a ∈ l.history
  indices : ∀ a, Touches m region a →
    firstNatIndex? a l.history.reverse = firstNatIndex? a r.history.reverse

private theorem plain {m : RawMolecule} {n : CanonicalBranchNode} (deep : 3 ≤ n.history.length) (a : Nat) :
    m.canonicalBondOrder n a = m.bondOrder n.atom a := by
  unfold canonicalBondOrder
  split <;> try rfl
  rename_i eq
  simp [eq] at deep

private theorem Related.seeds {m region l r} (h : Related m region l r) :
    m.canonicalChildCopies l = m.canonicalChildCopies r := by
  unfold canonicalChildCopies
  simp only [plain h.deep,plain (h.length ▸ h.deep),h.atom,h.parent]

private theorem Related.child_pair {m region l r} (h : Related m region l r) (live : l.forcedLeaf = false)
    (s : Nat × Nat) (mem : s ∈ m.canonicalChildCopies l) : Related m region (child l s) (child r s) := by
  obtain ⟨_,_,_,pos⟩ := m.canonicalChildCopies_source l s mem
  rw [plain h.deep] at pos
  have edge : 0 < m.bondOrder l.atom s.1 := Nat.zero_lt_of_lt pos
  have near : Touches m region s.1 := Or.inr ⟨_,h.live live,edge⟩
  have index := h.indices s.1 near
  have visits : l.history.contains s.1 = r.history.contains s.1 := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem, List.mem_reverse] using
      (index_mem.symm.trans ((show _ ↔ _ from by rw [index]).trans index_mem) :
        s.1 ∈ l.history.reverse ↔ s.1 ∈ r.history.reverse)
  have dist : l.depth = r.depth := by simp [CanonicalBranchNode.depth,h.length]
  have old : canonicalHistoryDistance l s.1 = canonicalHistoryDistance r s.1 := by
    simp only [canonicalHistoryDistance,index,dist]
  refine ⟨rfl,h.atom,?_,congrArg Nat.succ h.length,by change 3 ≤ l.history.length+1; have := h.deep; omega,
    near,?_,fun p hp a e out => List.mem_cons_of_mem _ (h.closed p hp a e out),?_⟩
  · simp only [child,dist,visits,old]
  · intro real
    by_contra outside
    have back := h.closed l.atom (h.live live) s.1 edge outside
    by_cases zero : s.2 = 0 <;> simp [child,CanonicalBranchNode.forcedLeaf,zero,back] at real
  · intro a touch
    change firstNatIndex? a (s.1::l.history).reverse = firstNatIndex? a (s.1::r.history).reverse
    simp only [List.reverse_cons,extend_index,h.indices a touch,List.length_reverse,h.length]

private theorem Related.kids {m region l r} (h : Related m region l r) :
    List.Forall₂ (Related m region) (m.canonicalChildren l) (m.canonicalChildren r) := by
  have leaf : l.forcedLeaf = r.forcedLeaf := by simp [CanonicalBranchNode.forcedLeaf,h.tag]
  cases live : l.forcedLeaf with
  | true => simp [canonicalChildren,live,← leaf]
  | false =>
    rw [expand m l live,expand m r (leaf ▸ live),← h.seeds]
    have pairs (xs : List (Nat × Nat)) (inc : ∀ a ∈ xs, a ∈ m.canonicalChildCopies l) :
        List.Forall₂ (Related m region) (xs.map (child l)) (xs.map (child r)) := by
      induction xs with
      | nil => exact .nil
      | cons a xs ih =>
        exact .cons (h.child_pair live a (inc _ (by simp))) (ih (fun b hb => inc b (by simp [hb])))
    exact pairs _ (fun _ => id)

private theorem Related.root_obs {m region l r} (h : Related m region l r) {a b f g}
    (ha : m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation l f = some a)
    (hb : m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation r g = some b) : obs a = obs b := by
  have label : m.canonicalRule1aLabelAuthoritative? l = m.canonicalRule1aLabelAuthoritative? r := by
    simp only [canonicalRule1aLabelAuthoritative?,h.tag,h.atom,h.parent]
  have distance : representedRule1bObservation l = representedRule1bObservation r := by
    have index : firstNatIndex? r.atom l.history.reverse = firstNatIndex? r.atom r.history.reverse :=
      h.atom ▸ h.indices l.atom h.near
    simp only [representedRule1bObservation,h.tag,canonicalRepresentedSphere?,CanonicalBranchNode.depth,
      h.length,h.atom,index]
  obtain ⟨z,hz,next⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨d,hd,e⟩ := Option.bind_eq_some_iff.mp next
  cases e
  simp [canonicalRootKeyAuthoritativeWithRule1b?,← label,← distance,hz,hd] at hb
  subst b
  simp only [obs,h.tag,h.atom]

private theorem kids_obs {m : RawMolecule} {region : Nat → Prop} (f : CanonicalBranchNode → Option CanonicalBranchKey)
    (agree : ∀ {l r}, Related m region l r → ∀ {x y}, f l = some x → f r = some y → obs x = obs y)
    {ls rs xs ys} (pairs : List.Forall₂ (Related m region) ls rs)
    (left : ls.mapM f = some xs) (right : rs.mapM f = some ys) : xs.map obs = ys.map obs := by
  induction pairs generalizing xs ys with
  | nil => cases left; cases right; rfl
  | cons h _ ih =>
    rw [List.mapM_cons] at left right
    obtain ⟨a,ha,t⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨as,has,e⟩ := Option.bind_eq_some_iff.mp t
    cases e
    obtain ⟨b,hb,t⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨bs,hbs,e⟩ := Option.bind_eq_some_iff.mp t
    cases e
    simp only [List.map_cons,agree h ha hb,ih has hbs]

private theorem build_obs {m region} (fuel : Nat) {l r} (h : Related m region l r)
    {a b : CanonicalBranchKey}
    (left : m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation fuel l = some a)
    (right : m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation fuel r = some b) :
    obs a = obs b := by
  induction fuel generalizing l r a b with
  | zero => exact h.root_obs left right
  | succ fuel ih =>
    have pairs := h.kids
    have terminal : m.canonicalTerminal l = m.canonicalTerminal r := by
      have sizes := pairs.length_eq
      simp only [canonicalTerminal,CanonicalBranchNode.forcedLeaf,h.tag]
      cases x : m.canonicalChildren l <;> cases y : m.canonicalChildren r <;> simp_all
    rw [buildCanonicalBranchKeyAuthoritativeWithRule1b] at left right
    by_cases leaf : m.canonicalTerminal l = true
    · rw [if_pos leaf] at left
      rw [← terminal,if_pos leaf] at right
      exact h.root_obs left right
    rw [if_neg leaf] at left
    rw [← terminal,if_neg leaf] at right
    dsimp only at left right
    split at left <;> try contradiction
    split at right <;> try contradiction
    obtain ⟨xs,lx,t⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨ss,ls,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp t
    cases e
    obtain ⟨ys,ry,t⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨tt,rs,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨y,hy,e⟩ := Option.bind_eq_some_iff.mp t
    cases e
    exact assemble_same (h.root_obs hx hy) (sorted_same (List.Perm.of_eq (kids_obs _ ih pairs lx ry)) ls rs)

/-- A core traversal with two or more atoms, in physical order. -/
structure Route where
  root : Nat
  middle : List Nat
  last : Nat
  deriving Repr

def Route.atoms (r : Route) := (r.root :: r.middle) ++ [r.last]

def Route.Valid (r : Route) (m : RawMolecule) (v : Nat) : Prop :=
  r.root < m.atomCount ∧ (r.atoms ++ [v]).Nodup ∧
    (r.atoms ++ [v]).IsChain (fun x y => 0 < m.bondOrder x y)

instance (r : Route) (m : RawMolecule) (v : Nat) : Decidable (r.Valid m v) := by
  unfold Route.Valid
  infer_instance

/-- Check only bonds incident to the proposed exterior region. Its atoms
must be fresh in both routes. At every exit, both routes must have visited
the endpoint at the same position counted from their respective roots. -/
def sameBoundary (m : RawMolecule) (region left right : List Nat) : Bool :=
  region.all fun p => decide (p < m.atomCount) && !left.contains p && !right.contains p &&
    (m.writtenNeighbors p).all fun a => region.contains a ||
      ((firstNatIndex? a left).isSome && firstNatIndex? a left == firstNatIndex? a right)

private structure Boundary (m : RawMolecule) (region : Nat → Prop) (xs ys : List Nat) : Prop where
  fresh : ∀ p, region p → p ∉ xs ∧ p ∉ ys
  exits : ∀ p, region p → ∀ a, 0 < m.bondOrder p a → ¬ region a →
    a ∈ xs ∧ firstNatIndex? a xs = firstNatIndex? a ys

private theorem boundary_of_check {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    {region xs ys} (ok : sameBoundary m region xs ys = true) : Boundary m (· ∈ region) xs ys := by
  have row := List.all_eq_true.mp ok
  constructor
  · intro p hp
    have h := row p hp
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact ⟨by simpa using h.1.1.2,by simpa using h.1.2⟩
  · intro p hp a edge out
    have h := row p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have facts := WrittenNeighborExact.at m admit.2 ⟨p,h.1.1.1⟩
    have bound := m.neighbor_lt_atomCount_of_bondOrder_pos admit.1.1 p a
      (by rintro rfl; simp [bondOrder] at edge) edge
    have hit := List.all_eq_true.mp h.2 a ((facts.2.2 ⟨a,bound⟩).mpr edge)
    simpa [out,index_mem] using hit

private theorem Boundary.index {m region xs ys} (h : Boundary m region xs ys) {a}
    (touch : Touches m region a) : firstNatIndex? a xs = firstNatIndex? a ys := by
  by_cases inside : region a
  · have fresh := h.fresh a inside
    have absent (zs : List Nat) (miss : a ∉ zs) : firstNatIndex? a zs = none := by
      cases got : firstNatIndex? a zs with
      | none => rfl
      | some d => exact False.elim (miss (index_mem.mp (by simp [got])))
    rw [absent xs fresh.1,absent ys fresh.2]
  · obtain ⟨p,hp,e⟩ := touch.resolve_left inside
    exact (h.exits p hp a e inside).2

/-- The incoming atom and absolute core length can themselves be recovered
from boundary positions because the incoming edge touches the fresh ligand. -/
private theorem ports {m v region} {l r : Route} (lv : l.Valid m v) (rv : r.Valid m v)
    (atLigand : region v) (h : Boundary m region l.atoms r.atoms) :
    l.last = r.last ∧ l.atoms.length = r.atoms.length := by
  have hits (s : Route) (valid : s.Valid m v) :
      Touches m region s.last ∧ firstNatIndex? s.last s.atoms = some (s.root::s.middle).length := by
    have chain : ((s.root::s.middle) ++ [s.last,v]).IsChain (fun x y => 0 < m.bondOrder x y) := by
      simpa only [Route.atoms,List.append_assoc,List.singleton_append] using valid.2.2
    have e := (List.isChain_append_cons_cons.mp chain).2.1
    have simple := valid.2.1.of_append_left
    exact ⟨Or.inr ⟨v,atLigand,by rwa [m.bondOrder_symm]⟩,
      firstNatIndex?_append_singleton_of_not_mem _ _ (fun mem => simple.disjoint mem (by simp))⟩
  have ⟨tl,il⟩ := hits l lv
  have ⟨tr,ir⟩ := hits r rv
  have onR := RawMolecule.firstNatIndex?_eq_some_imp_getElem? _ _ _ ((h.index tl).symm.trans il)
  have onL := RawMolecule.firstNatIndex?_eq_some_imp_getElem? _ _ _ ((h.index tr).trans ir)
  have lenR := (List.getElem?_eq_some_iff.mp onR).1
  have lenL := (List.getElem?_eq_some_iff.mp onL).1
  simp only [Route.atoms,List.length_append,List.length_nil,List.length_cons] at lenR lenL
  have same : l.middle.length = r.middle.length := by omega
  have eq : (l.root::l.middle).length = (r.root::r.middle).length := by simp [same]
  rw [eq] at onR
  exact ⟨by simpa [Route.atoms] using onR.symm,by simp [Route.atoms,same]⟩

private def tip (r : Route) (v : Nat) : CanonicalBranchNode :=
  ⟨v,r.last,v::r.atoms.reverse,.realAtom⟩

private theorem built_tip {m : RawMolecule} {v k} (r : Route)
    (ok : RingEndocyclicClosure.armKey? m r.atoms v = some k) :
    m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation (m.atomCount+1) (tip r v) =
      some k := by
  obtain ⟨n,sel,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨key,built,returned⟩ := Option.bind_eq_some_iff.mp rest
  by_cases complete : key.complete = true
  · simp [complete] at returned
    subst key
    have shape := (entered (root := r.root) (steps := r.middle ++ [r.last]) sel).2
    have result : n = tip r v := by
      rw [shape,List.foldl_append]
      simp [realStep,fold_history,canonicalCenterRoot,tip,Route.atoms]
    rwa [← result]
  · simp [complete] at returned

private theorem entry_related {m v region} {l r : Route} (lv : l.Valid m v) (rv : r.Valid m v)
    (atLigand : region v) (h : Boundary m region l.atoms r.atoms) :
    Related m region (tip l v) (tip r v) := by
  have ⟨parent,length⟩ := ports lv rv atLigand h
  refine ⟨rfl,parent,rfl,by simp [tip,length],by simp [tip,Route.atoms],Or.inl atLigand,
    fun _ => atLigand,?_,?_⟩
  · intro p hp a e out
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (h.exits p hp a e out).1)
  · intro a touch
    simp only [tip,List.reverse_cons,List.reverse_reverse,extend_index,h.index touch,length]

/-- Agreement on the exposed boundary suffices for both complete production
keys to exist and for all their comparison-visible constitutional columns
to agree. Routes may visit different atoms and may begin at different roots. -/
theorem boundary_columns {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (valence : m.ValenceOK) (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    {l r : Route} {v : Nat} (lv : l.Valid m v) (rv : r.Valid m v)
    (region : List Nat) (entry : v ∈ region) (checked : sameBoundary m region l.atoms r.atoms = true) :
    ∃ x y, RingEndocyclicClosure.armKey? m l.atoms v = some x ∧
      RingEndocyclicClosure.armKey? m r.atoms v = some y ∧
      mapCanonicalAtomicLayers x.rule1a = mapCanonicalAtomicLayers y.rule1a ∧
      x.rule1b = y.rule1b ∧ x.rule2 = y.rule2 := by
  have build (s : Route) (ok : s.Valid m v) :=
    (RingArmPathDomain.arm_key_domain admit.1 valence matching s.root (s.middle++[s.last]) v).mpr
      (show s.Valid m v from ok)
  obtain ⟨x,hx⟩ := build l lv
  obtain ⟨y,hy⟩ := build r rv
  have eq := build_obs (m.atomCount+1) (entry_related lv rv entry (boundary_of_check admit checked))
    (built_tip l hx) (built_tip r hy)
  exact ⟨x,y,hx,hy,congrArg CanonicalRule3Observable.rule1a eq,
    congrArg CanonicalRule3Observable.rule1b eq,congrArg CanonicalRule3Observable.rule2 eq⟩

private def grow (m : RawMolecule) (xs ys : List Nat) (s : Finset Nat) : Finset Nat :=
  s ∪ s.biUnion fun p => (m.writtenNeighbors p).toFinset.filter
    (fun a => a < m.atomCount ∧ a ∉ xs ∧ a ∉ ys)

private theorem grow_mem {m xs ys s a} :
    a ∈ grow m xs ys s ↔ a ∈ s ∨
      (∃ p ∈ s, a ∈ m.writtenNeighbors p) ∧ a < m.atomCount ∧ a ∉ xs ∧ a ∉ ys := by
  simp [grow]
  aesop

private def flood (m : RawMolecule) (xs ys : List Nat) : Nat → Finset Nat → Finset Nat
  | 0,s => s
  | fuel+1,s => let next := grow m xs ys s
                if next = s then s else flood m xs ys fuel next

private theorem flood_contains (m : RawMolecule) (xs ys : List Nat) (fuel : Nat) (s : Finset Nat) :
    s ⊆ flood m xs ys fuel s := by
  induction fuel generalizing s with
  | zero => exact fun _ h => h
  | succ f ih =>
    unfold flood
    dsimp only
    split <;> first | exact fun _ h => h | exact fun _ h => ih _ (grow_mem.mpr (Or.inl h))

private theorem flood_subset {m xs ys} (fuel : Nat) {s t : Finset Nat} (inc : s ⊆ t)
    (closed : grow m xs ys t ⊆ t) : flood m xs ys fuel s ⊆ t := by
  induction fuel generalizing s with
  | zero => exact inc
  | succ f ih =>
    unfold flood
    dsimp only
    split <;> try exact inc
    apply ih
    intro a ha
    rcases grow_mem.mp ha with inside | ⟨⟨p,hp,edge⟩,other⟩
    · exact inc inside
    · exact closed (grow_mem.mpr (Or.inr ⟨⟨p,inc hp,edge⟩,other⟩))

private theorem flood_closed (m : RawMolecule) (xs ys : List Nat) (fuel : Nat) (s : Finset Nat)
    (bound : s ⊆ Finset.range m.atomCount) (enough : m.atomCount ≤ s.card+fuel) :
    grow m xs ys (flood m xs ys fuel s) ⊆ flood m xs ys fuel s := by
  have nextBound : grow m xs ys s ⊆ Finset.range m.atomCount := by
    intro a ha
    rcases grow_mem.mp ha with h | h
    · exact bound h
    · exact Finset.mem_range.mpr h.2.1
  have incl : s ⊆ grow m xs ys s := fun _ h => grow_mem.mpr (Or.inl h)
  induction fuel generalizing s with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le bound (by simpa using enough)
    simpa only [flood,eq] using nextBound
  | succ f ih =>
    unfold flood
    dsimp only
    split
    · rename_i fixed
      rw [fixed]
    · rename_i bigger
      have growth := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,Ne.symm bigger⟩)
      exact ih _ nextBound (by omega) (by
        intro a ha
        rcases grow_mem.mp ha with h | h
        · exact nextBound h
        · exact Finset.mem_range.mpr h.2.1) (fun _ h => grow_mem.mpr (Or.inl h))

/-- Use ordinary lists for the executable search so closed molecular
certificates also reduce directly in the kernel. -/
private def growList (m : RawMolecule) (xs ys s : List Nat) : List Nat :=
  (s ++ (s.flatMap m.writtenNeighbors).filter fun a =>
    decide (a < m.atomCount) && !xs.contains a && !ys.contains a).dedup

private theorem growList_set (m : RawMolecule) (xs ys s : List Nat) :
    (growList m xs ys s).toFinset = grow m xs ys s.toFinset := by
  ext a
  simp [growList,grow_mem,and_assoc]

private def floodList (m : RawMolecule) (xs ys : List Nat) : Nat → List Nat → List Nat
  | 0,s => s
  | f+1,s => let next := growList m xs ys s
             if next.all s.contains then s else floodList m xs ys f next

private theorem floodList_set (m : RawMolecule) (xs ys : List Nat) (fuel : Nat) (s : List Nat) :
    (floodList m xs ys fuel s).toFinset = flood m xs ys fuel s.toFinset := by
  induction fuel generalizing s with
  | zero => rfl
  | succ f ih =>
    have closed : (growList m xs ys s).all s.contains = true ↔ grow m xs ys s.toFinset = s.toFinset := by
      rw [List.all_eq_true]
      constructor
      · intro done
        apply Finset.Subset.antisymm _ (fun a ha => grow_mem.mpr (Or.inl ha))
        intro a ha
        rw [← growList_set] at ha
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (done a (List.mem_toFinset.mp ha)))
      · intro eq a ha
        apply List.contains_iff_mem.mpr
        have mem := List.mem_toFinset.mpr ha
        rw [growList_set,eq] at mem
        exact List.mem_toFinset.mp mem
    simp only [floodList,flood,closed]
    split <;> first | rfl | rw [ih,growList_set]

/-- Grow the fresh exterior from the ligand atom, stopping at either core.
Early termination occurs when a pass adds no atom. -/
def exterior (m : RawMolecule) (left right : List Nat) (v : Nat) : List Nat :=
  floodList m left right m.atomCount [v]

private theorem exterior_mem {m left right v a} :
    a ∈ exterior m left right v ↔ a ∈ flood m left right m.atomCount {v} := by
  rw [← List.mem_toFinset,exterior,floodList_set]
  simp

/-- A finite test of whether any exterior region can certify this pair of
routes. The comparison keys themselves are never built by this test. -/
def protected? (m : RawMolecule) (left right : List Nat) (v : Nat) : Bool :=
  sameBoundary m (exterior m left right v) left right

private theorem contains_entry (m : RawMolecule) (xs ys : List Nat) (v : Nat) :
    v ∈ exterior m xs ys v := by
  exact exterior_mem.mpr
    (flood_contains m xs ys m.atomCount {v} (Finset.mem_singleton_self v))

/-- The search is complete for the boundary criterion. Failure rules out
every possible certificate region. Other reasons for coincident keys remain possible. -/
theorem protected_iff (m : RawMolecule) (xs ys : List Nat) (v : Nat) :
    protected? m xs ys v = true ↔ ∃ region, v ∈ region ∧ sameBoundary m region xs ys = true := by
  constructor
  · intro ok
    exact ⟨_,contains_entry m xs ys v,ok⟩
  · rintro ⟨region,entry,ok⟩
    have row (p : Nat) (hp : p ∈ region) : p < m.atomCount ∧ p ∉ xs ∧ p ∉ ys ∧
        ∀ a ∈ m.writtenNeighbors p, a ∉ region →
          (firstNatIndex? a xs).isSome = true ∧ firstNatIndex? a xs = firstNatIndex? a ys := by
      have checked := List.all_eq_true.mp ok p hp
      simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      refine ⟨checked.1.1.1,by simpa using checked.1.1.2,by simpa using checked.1.2,?_⟩
      intro a edge out
      simpa [out] using List.all_eq_true.mp checked.2 a edge
    let s : Finset Nat := flood m xs ys m.atomCount {v}
    have sub : s ⊆ region.toFinset := by
      apply flood_subset _ (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr entry))
      intro a ha
      rcases grow_mem.mp ha with h | ⟨⟨p,hp,edge⟩,_,fresh,_⟩
      · exact h
      · by_contra missed
        have h := (row p (List.mem_toFinset.mp hp)).2.2.2 a edge (by simpa using missed)
        exact fresh (index_mem.mp h.1)
    have closed : grow m xs ys s ⊆ s := flood_closed m xs ys _ _ (by simpa using (row v entry).1) (by simp)
    apply List.all_eq_true.mpr
    intro p hp
    have member : p ∈ s := exterior_mem.mp hp
    have ⟨bound,hx,hy,next⟩ := row p (List.mem_toFinset.mp (sub member))
    simp only [bound,decide_true,Bool.true_and,List.contains_eq_mem,Bool.and_eq_true]
    refine ⟨⟨by simpa using hx,by simpa using hy⟩,List.all_eq_true.mpr ?_⟩
    intro a edge
    by_cases inside : a ∈ s
    · simp [exterior_mem.mpr inside]
    · have missed : a ∉ region := by
        intro ha
        have ⟨ba,ax,ay,_⟩ := row a ha
        exact inside (closed (grow_mem.mpr (Or.inr ⟨⟨p,member,edge⟩,ba,ax,ay⟩)))
      have good := next a edge missed
      simp [← good.2,good.1]

theorem protected_columns {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (valence : m.ValenceOK) (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    {l r : Route} {v : Nat} (lv : l.Valid m v) (rv : r.Valid m v)
    (checked : protected? m l.atoms r.atoms v = true) :
    ∃ x y, RingEndocyclicClosure.armKey? m l.atoms v = some x ∧
      RingEndocyclicClosure.armKey? m r.atoms v = some y ∧
      mapCanonicalAtomicLayers x.rule1a = mapCanonicalAtomicLayers y.rule1a ∧
      x.rule1b = y.rule1b ∧ x.rule2 = y.rule2 :=
  boundary_columns admit valence matching lv rv _ (contains_entry ..) checked

/-- The two ligands may have different exterior regions. Successful
boundary tests for both preserve the actual constitutional decision,
including a strict priority in either direction or an exact tie. -/
theorem protected_order {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (valence : m.ValenceOK) (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    {l r : Route} {a b : Nat} (la : l.Valid m a) (ra : r.Valid m a) (lb : l.Valid m b) (rb : r.Valid m b)
    (ca : protected? m l.atoms r.atoms a = true) (cb : protected? m l.atoms r.atoms b = true) :
    ∃ o, RingArmPathDomain.compareArms? m l.root (l.middle ++ [l.last]) a b = some o ∧
      RingArmPathDomain.compareArms? m r.root (r.middle ++ [r.last]) a b = some o := by
  obtain ⟨x,y,hx,hy,atA,dsA,msA⟩ := protected_columns admit valence matching la ra ca
  obtain ⟨u,v,hu,hv,atB,dsB,msB⟩ := protected_columns admit valence matching lb rb cb
  have left : obs x = obs y := by simp only [obs,atA,dsA,msA]
  have right : obs u = obs v := by simp only [obs,atB,dsB,msB]
  have cmp : compareCanonicalBranchKeys x u = compareCanonicalBranchKeys y v := by
    rw [← obs_compare,← obs_compare,left,right]
  change RingEndocyclicClosure.armKey? m (l.root::(l.middle++[l.last])) a = _ at hx
  change RingEndocyclicClosure.armKey? m (r.root::(r.middle++[r.last])) a = _ at hy
  change RingEndocyclicClosure.armKey? m (l.root::(l.middle++[l.last])) b = _ at hu
  change RingEndocyclicClosure.armKey? m (r.root::(r.middle++[r.last])) b = _ at hv
  exact ⟨compareCanonicalBranchKeys x u,by simp [RingArmPathDomain.compareArms?,hx,hu],by simp [RingArmPathDomain.compareArms?,hy,hv,cmp]⟩

end TetraStereo.Engine.RingConstitutionalBoundary
assert_kernel_only TetraStereo.Engine.RingConstitutionalBoundary.boundary_columns
assert_kernel_only TetraStereo.Engine.RingConstitutionalBoundary.protected_iff
assert_kernel_only TetraStereo.Engine.RingConstitutionalBoundary.protected_columns
assert_kernel_only TetraStereo.Engine.RingConstitutionalBoundary.protected_order
