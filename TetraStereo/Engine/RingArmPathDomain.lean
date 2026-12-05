import TetraStereo.Engine.RingRationalLigand
import TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality
import TetraStereo.OneCenter.CertifiedOwnerContextRule3Source

/-! Complete ligand keys on paths specified solely by the molecular graph. -/
namespace TetraStereo.Engine.RingArmPathDomain
open OneCenter RawMolecule RingEndocyclicClosure RingRationalLigand
open AuthoritativeCIPCursorSupport AuthoritativeCIPMoleculeCursorRanking
open AuthoritativeCIPValenceBondingNumber AuthoritativeCIPMancudeTotality
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private mapM_exists_all_complete from TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality
open private child child_seed expand realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut
open private advance advance_shape from TetraStereo.Engine.RingEndocyclicClosure
open private slots label? singleton stack from TetraStereo.Engine.RingRationalLigand

/-- The represented-atom distance is defined on every generated occurrence,
including forward and backward multiple-bond copies. -/
theorem represented_total {m : RawMolecule} {root n} (generated : CanonicalCenterTreeNode m root n) :
    ∃ d, representedRule1bObservation n = some d := by
  have h := Rule1bRepresentedAtomObservation.firstNatIndex?_eq_some_of_mem n.atom
    (List.mem_reverse.mpr (List.mem_of_head? generated.history_head))
  cases tag : n.provenance <;> simp [representedRule1bObservation,tag] <;> exact h

/-- A Rule 1b observer defined on the generated tree yields a complete
constitutional key on every proper descendant at the physical depth bound. -/
theorem complete_descendant {m : RawMolecule} {root : Nat} (bound : root < m.atomCount)
    (well : m.WellFormed) (width : CanonicalCenterBondingNumberSix m root)
    (labels : MancudeRule1aSupported m) (observe : CanonicalBranchNode → Option Nat)
    (total : ∀ n, CanonicalCenterTreeNode m root n → ∃ d, observe n = some d)
    (fuel : Nat) {n : CanonicalBranchNode} (desc : CanonicalCenterDescendantNode m root n)
    (budget : m.atomCount+1 ≤ n.history.length+fuel) :
    ∃ k, m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe fuel n = some k ∧ k.complete = true := by
  have rootKey {p} (gen : CanonicalCenterTreeNode m root p) :
      ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? observe p true = some k ∧ k.complete = true := by
    obtain ⟨l,hl⟩ := canonicalRule1aLabelAuthoritative?_exists m labels p
    obtain ⟨d,hd⟩ := total p gen
    simp [canonicalRootKeyAuthoritativeWithRule1b?,hl,hd]
  induction fuel generalizing n with
  | zero =>
    have terminal : m.canonicalTerminal n = true := by
      by_contra h
      have real : n.forcedLeaf = false := Bool.eq_false_iff.mpr (fun leaf => h (by simp [canonicalTerminal,leaf]))
      have := desc.generated.real_history_length_le_atomCount bound well (real_of_forcedLeaf_eq_false real)
      omega
    simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal] using rootKey desc.generated
  | succ fuel ih =>
    by_cases terminal : m.canonicalTerminal n = true
    · simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal] using rootKey desc.generated
    obtain ⟨p,gen,mem⟩ := desc
    have generated := CanonicalCenterTreeNode.child gen mem
    have recover := canonicalOriginalParent?_eq_some_of_child gen mem
    have w := width n generated
    have fits : ¬authoritativeChildSlots < (m.canonicalChildren n).length := by
      simp [recover,authoritativeChildSlots] at w ⊢
      omega
    obtain ⟨kids,hkids,complete⟩ := mapM_exists_all_complete
      (m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe fuel) (m.canonicalChildren n)
      (fun q member => ih ⟨n,generated,member⟩ (by have := child_history_length member; omega))
    obtain ⟨sorted,hs⟩ := sortCanonicalKeys?_exists_of_all_complete kids complete
    have allDone := (sortCanonicalKeys?_perm _ _ hs).all_eq (f := fun k => k.complete)
    obtain ⟨r,hr,rc⟩ := rootKey generated
    exact ⟨assembleCanonicalBranchKey r sorted,by
      simp [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal,fits,hkids,hs,allDone,complete,hr],rc⟩

private theorem step_iff {m : RawMolecule} {root n} (gen : CanonicalCenterTreeNode m root n)
    (real : n.provenance = .realAtom) (prev : n.parent ∈ n.history) (a : Nat) :
    advance m n a = if 0 < m.bondOrder n.atom a ∧ a ∉ n.history then some (realStep n a) else none := by
  have here := List.mem_of_head? gen.history_head
  split
  · rename_i ok
    have s := child_seed m n a 0 (fun eq => ok.2 (eq ▸ here)) (fun eq => ok.2 (eq ▸ prev))
      ok.1 (canonicalBondOrder_pos_of_bondOrder_pos _ _ _ ok.1)
    have member : realStep n a ∈ m.canonicalChildren n := by
      rw [expand m n (by simp [CanonicalBranchNode.forcedLeaf,real])]
      exact List.mem_map.mpr ⟨(a,0),s,by simp [child,realStep,ok.2]⟩
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨_,member,by simp [realStep,CanonicalBranchNode.forcedLeaf]⟩ :
        (advance m n a).isSome)
    exact hq.trans (congrArg some (advance_shape hq))
  · rename_i invalid
    cases h : advance m n a with
    | none => rfl
    | some q =>
      have member := List.mem_of_find?_eq_some (show (m.canonicalChildren n).find? _ = some q from h)
      have shape := advance_shape h
      subst q
      exact False.elim (invalid ⟨CertifiedOwnerContextRule3Source.canonicalChildren_bondOrder_pos m
        gen.history_head member,real_child_not_mem_history member rfl⟩)

private theorem walk_iff {m : RawMolecule} {root n} (gen : CanonicalCenterTreeNode m root n)
    (real : n.provenance = .realAtom) (prev : n.parent ∈ n.history) (steps : List Nat) :
    (∃ q, steps.foldlM (advance m) n = some q) ↔
      steps.Nodup ∧ steps.Disjoint n.history ∧
        (n.atom :: steps).IsChain (fun a b => 0 < m.bondOrder a b) := by
  induction steps generalizing n with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldlM_cons]
    have step := step_iff gen real prev a
    by_cases ok : 0 < m.bondOrder n.atom a ∧ a ∉ n.history
    · rw [if_pos ok] at step
      have member := List.mem_of_find?_eq_some (show (m.canonicalChildren n).find? _ = some _ from step)
      rw [step]
      change (∃ q, rest.foldlM (advance m) (realStep n a) = some q) ↔ _
      rw [ih (.child gen member) rfl (List.mem_cons_of_mem _ (List.mem_of_head? gen.history_head))]
      simp [realStep,List.nodup_cons,List.disjoint_cons_left,List.disjoint_cons_right,
        List.isChain_cons_cons,ok.1,ok.2,and_assoc,and_left_comm]
    · rw [step,if_neg ok]
      simp [List.nodup_cons,List.disjoint_cons_left,List.isChain_cons_cons]
      tauto

private theorem walk_result {m : RawMolecule} {root n q} (gen : CanonicalCenterTreeNode m root n)
    (steps : List Nat) (read : steps.foldlM (advance m) n = some q) :
    CanonicalCenterTreeNode m root q ∧ q = steps.foldl realStep n := by
  induction steps generalizing n with
  | nil => cases read; exact ⟨gen,rfl⟩
  | cons a rest ih =>
    obtain ⟨next,sel,tail⟩ := Option.bind_eq_some_iff.mp (by simpa only [List.foldlM_cons] using read)
    have member := List.mem_of_find?_eq_some (show (m.canonicalChildren n).find? _ = some next from sel)
    have h := ih (.child gen member) tail
    exact ⟨h.1,by simpa only [advance_shape sel,List.foldl_cons,realStep] using h.2⟩

/-- Precisely the simple bonded paths beginning at a real atom can be
followed as real occurrences, for any bond orders and any core length. -/
theorem occurrence_domain (m : RawMolecule) (root : Nat) (steps : List Nat) :
    (∃ q, RingChemicalPriority.occurrence? m (root :: steps) = some q) ↔
      root < m.atomCount ∧ (root :: steps).Nodup ∧
      (root :: steps).IsChain (fun a b => 0 < m.bondOrder a b) := by
  by_cases bound : root < m.atomCount
  · simp only [RingChemicalPriority.occurrence?,bound,guard_true,pure_bind,true_and]
    change (∃ q, steps.foldlM (advance m) (canonicalCenterRoot root) = some q) ↔ _
    rw [walk_iff (CanonicalCenterTreeNode.root (mol := m) (center := root)) rfl (by simp [canonicalCenterRoot])]
    simp [canonicalCenterRoot,List.nodup_cons,and_left_comm,and_assoc]
  · simp [RingChemicalPriority.occurrence?,guard,bound]

private theorem entered {m : RawMolecule} {root : Nat} {steps : List Nat} {v n}
    (ok : RingChemicalPriority.occurrence? m (root :: (steps ++ [v])) = some n) :
    CanonicalCenterDescendantNode m root n ∧
      n = realStep (steps.foldl realStep (canonicalCenterRoot root)) v := by
  by_cases bound : root < m.atomCount
  · have joined : ((steps.foldlM (advance m) (canonicalCenterRoot root)).bind fun p => advance m p v) = some n := by
      simpa [RingChemicalPriority.occurrence?,advance,guard,bound,List.foldlM_append] using ok
    obtain ⟨p,hp,hn⟩ := Option.bind_eq_some_iff.mp joined
    have member := List.mem_of_find?_eq_some (show (m.canonicalChildren p).find? _ = some n from hn)
    have mid := walk_result (CanonicalCenterTreeNode.root (mol := m) (center := root)) steps hp
    exact ⟨⟨p,mid.1,member⟩,by rw [advance_shape hn,mid.2]; rfl⟩
  · simp [RingChemicalPriority.occurrence?,guard,bound] at ok

/-- On the valence and localized maximum-matching domain the actual complete
production key exists exactly on simple bonded paths. -/
theorem arm_key_domain {m : RawMolecule} (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : LocalizedMancudeKekuleAdmissible m) (root : Nat) (steps : List Nat) (v : Nat) :
    (∃ k, armKey? m (root::steps) v = some k) ↔
      root < m.atomCount ∧ (root :: (steps ++ [v])).Nodup ∧
        (root :: (steps ++ [v])).IsChain (fun a b => 0 < m.bondOrder a b) := by
  rw [← occurrence_domain]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨n,sel,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨n,sel⟩
  · rintro ⟨n,sel⟩
    have bound := ((occurrence_domain m _ _).mp ⟨n,sel⟩).1
    have width := canonicalCenterBondingNumberSix_of_valence m root bound admit.1 admit.2 valence
    have labels := mancudeRule1aSupported_of_localizedKekuleAdmissible m admit.1 admit.2 matching
    obtain ⟨k,built,complete⟩ := complete_descendant bound admit.1 width labels representedRule1bObservation
      (fun _ g => represented_total g) (m.atomCount+1) (entered sel).1 (by omega)
    exact ⟨k,by simp [armKey?,sel,built,complete]⟩

/-- Constitutional comparison at the end of an explicitly selected core
traversal. A complete tie is returned as equality. -/
def compareArms? (m : RawMolecule) (root : Nat) (steps : List Nat) (a b : Nat) : Option Ordering := do
  let x ← armKey? m (root::steps) a
  let y ← armKey? m (root::steps) b
  return compareCanonicalBranchKeys x y

/-- The comparison, including exact ties, succeeds precisely when each
ligand extends the same core along a simple physical path. -/
theorem compareArms_domain {m : RawMolecule} (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : LocalizedMancudeKekuleAdmissible m) (root : Nat) (steps : List Nat) (a b : Nat) :
    (∃ o, compareArms? m root steps a b = some o) ↔ root < m.atomCount ∧
      ∀ v ∈ [a,b], (root :: (steps ++ [v])).Nodup ∧
        (root :: (steps ++ [v])).IsChain (fun x y => 0 < m.bondOrder x y) := by
  have both : (∃ o, compareArms? m root steps a b = some o) ↔
      (∃ x, armKey? m (root::steps) a = some x) ∧ (∃ y, armKey? m (root::steps) b = some y) := by
    constructor
    · rintro ⟨_,got⟩
      obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    · rintro ⟨⟨_,hx⟩,⟨_,hy⟩⟩
      simp [compareArms?,hx,hy]
  rw [both,arm_key_domain admit valence matching,arm_key_domain admit valence matching]
  simp only [List.forall_mem_cons]
  tauto

/-- For the independent rational walk the set of previously visited atoms
suffices, including at fractional multiple-bond copies and ring returns. -/
theorem table_visited_set (m : RawMolecule) (fuel : Nat) (s t : List Nat)
    (same : ∀ a, a ∈ s ↔ a ∈ t) (prev v : Nat) (piCopy : Bool) :
    table? m fuel s prev v piCopy = table? m fuel t prev v piCopy := by
  induction fuel generalizing s t prev v piCopy with
  | zero => rfl
  | succ fuel ih =>
    have visited : s.contains v = t.contains v := Bool.eq_iff_iff.mpr (by simpa using same v)
    have next (w : Nat) (i : Nat) := ih (v::s) (v::t)
      (fun a => by simp only [List.mem_cons,same]) v w (i != 0)
    simp only [table?,visited,next]

/-- The chemical hypotheses plus a simple bonded path give the entire
production key and the independently constructed rational table. The core
is listed in traversal order. Its final atom supplies the incoming bond. -/
theorem path_table {m : RawMolecule} (admit : m.StereochemicalAdmissible) (valence : m.ValenceOK)
    (matching : LocalizedMancudeKekuleAdmissible m) (root : Nat) (steps : List Nat) (v : Nat)
    (bound : root < m.atomCount) (deep : 2 ≤ (root :: steps).length)
    (simple : (root :: (steps ++ [v])).Nodup)
    (edges : (root :: (steps ++ [v])).IsChain (fun a b => 0 < m.bondOrder a b)) :
    ∃ k, armKey? m (root::steps) v = some k ∧
      table? m (m.atomCount+1) (root::steps).reverse ((root::steps).getLast?.getD root) v false =
        some (mapCanonicalAtomicLayers k.rule1a) := by
  obtain ⟨k,read⟩ := (arm_key_domain admit.1 valence matching root steps v).mpr ⟨bound,simple,edges⟩
  obtain ⟨n,sel,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨key,built,returned⟩ := Option.bind_eq_some_iff.mp rest
  by_cases complete : key.complete = true
  · simp [complete] at returned
    subst key
    let p := steps.foldl realStep (canonicalCenterRoot root)
    have hist : p.history = (root::steps).reverse := by simp [p,fold_history,canonicalCenterRoot]
    have hd : p.history.head? = some p.atom := by
      have start {q : CanonicalBranchNode} (h : q.history.head? = some q.atom) (xs : List Nat) :
          (xs.foldl realStep q).history.head? = some (xs.foldl realStep q).atom := by
        induction xs generalizing q with
        | nil => exact h
        | cons a xs ih => exact ih (q := realStep q a) rfl
      exact start rfl steps
    have last : (root::steps).getLast?.getD root = p.atom := by
      rw [← List.head?_reverse,← hist,hd]; rfl
    have facts := entered sel
    have vb := (facts.1.generated.real_history bound admit.1.1 (facts.2 ▸ rfl)).2 v
      (by rw [facts.2]; exact List.mem_cons_self ..)
    have fresh := simple.disjoint (l₁ := root::steps) (l₂ := [v])
    have absent : v ∉ (root::steps).reverse := by
      intro h; exact fresh (List.mem_reverse.mp h) (by simp)
    rw [facts.2] at built
    change m.buildCanonicalBranchKeyAuthoritativeWithRule1b _ _ ⟨v,p.atom,v::p.history,.realAtom⟩ = _ at built
    rw [hist] at built
    refine ⟨k,read,?_⟩
    rw [last]
    exact core_history_table admit _ _ _ _ _ (by simpa using deep) vb absent built
  · simp [complete] at returned

/-- Any two simple bonded core routes with the same visited atoms and last
atom produce identical addressed Rule 1a entries for the same ligand.
Both complete keys exist. Their Rule 1b columns may still differ. -/
theorem route_invariant {m : RawMolecule} (admit : m.StereochemicalAdmissible) (valence : m.ValenceOK)
    (matching : LocalizedMancudeKekuleAdmissible m) {r s v : Nat} {xs ys : List Nat}
    (hr : r < m.atomCount) (hs : s < m.atomCount)
    (dx : 2 ≤ (r::xs).length) (dy : 2 ≤ (s::ys).length)
    (sx : (r::(xs ++ [v])).Nodup) (sy : (s::(ys ++ [v])).Nodup)
    (ex : (r::(xs ++ [v])).IsChain (fun a b => 0 < m.bondOrder a b))
    (ey : (s::(ys ++ [v])).IsChain (fun a b => 0 < m.bondOrder a b))
    (same : ∀ a, a ∈ r::xs ↔ a ∈ s::ys)
    (last : (r::xs).getLast?.getD r = (s::ys).getLast?.getD s) :
    ∃ x y, armKey? m (r::xs) v = some x ∧ armKey? m (s::ys) v = some y ∧
      mapCanonicalAtomicLayers x.rule1a = mapCanonicalAtomicLayers y.rule1a := by
  obtain ⟨x,hx,tx⟩ := path_table admit valence matching r xs v hr dx sx ex
  obtain ⟨y,hy,ty⟩ := path_table admit valence matching s ys v hs dy sy ey
  have eq := table_visited_set m (m.atomCount+1) (r::xs).reverse (s::ys).reverse
    (fun a => by simpa only [List.mem_reverse] using same a) ((s::ys).getLast?.getD s) v false
  rw [last,eq,ty] at tx
  exact ⟨x,y,hx,hy,(Option.some.inj tx).symm⟩

end TetraStereo.Engine.RingArmPathDomain
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.represented_total
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.complete_descendant
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.occurrence_domain
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.arm_key_domain
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.table_visited_set
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.path_table
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.route_invariant
assert_kernel_only TetraStereo.Engine.RingArmPathDomain.compareArms_domain
