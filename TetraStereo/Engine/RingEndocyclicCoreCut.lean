import TetraStereo.Engine.RingChemicalPriority

/-! An alkene partner already in the root history is exactly a terminal
copy on every first return along an exterior ligand. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingEndocyclicCoreCut
open OneCenter
open RawMolecule (CanonicalBranchNode)

/-- The occurrence tree retains physical atom identities at every real and
duplicate node. On a fully written C/H graph its labels determine atomic
numbers. The comparison never uses the numerical identities as priorities. -/
inductive Tree where
  | node (atom : Nat) (children : List Tree)

def tree (m : RawMolecule) (stop : Nat → Bool) : Nat → CanonicalBranchNode → Tree
  | 0, n => .node n.atom []
  | fuel+1, n => .node n.atom (if n.forcedLeaf || stop n.atom then []
      else (m.canonicalChildren n).map (tree m stop fuel))

private def child (n : CanonicalBranchNode) (seed : Nat × Nat) : CanonicalBranchNode :=
  {atom := seed.1, parent := n.atom, history := seed.1 :: n.history,
   provenance := if seed.2 != 0 then .multipleBondDuplicate n.depth
     else if n.history.contains seed.1 then .ringDuplicate (RawMolecule.canonicalHistoryDistance n seed.1)
     else .realAtom}

private theorem expand (m : RawMolecule) (n : CanonicalBranchNode) (real : n.forcedLeaf = false) :
    m.canonicalChildren n = (m.canonicalChildCopies n).map (child n) := by
  simp [RawMolecule.canonicalChildren,real,child]

/-- Constitutions with no special pyramidal oxido root edge use the written
bond order at every occurrence. In particular this holds for hydrocarbons. -/
def OrdinaryOrders (m : RawMolecule) : Prop := ∀ a b, m.isTrigonalPyramidalOxidoRootEdge a b = false

theorem ordinary_of_no_oxygen {m : RawMolecule} (h : ∀ a ∈ m.atoms, a.element ≠ .O) :
    OrdinaryOrders m := by
  intro a b
  unfold RawMolecule.isTrigonalPyramidalOxidoRootEdge
  cases ha : m.atomAt? a <;> cases hb : m.atomAt? b <;> try rfl
  have ne := h _ (listGet?_eq_some_implies_mem m.atoms b _ hb)
  simp [ne]

private theorem bond_order (m : RawMolecule) (ordinary : OrdinaryOrders m)
    (n : CanonicalBranchNode) (a : Nat) : m.canonicalBondOrder n a = m.bondOrder n.atom a := by
  unfold RawMolecule.canonicalBondOrder
  split <;> simp [ordinary _ _]

private theorem child_seed (m : RawMolecule) (n : CanonicalBranchNode) (p i : Nat)
    (distinct : p ≠ n.atom) (notParent : p ≠ n.parent) (positive : 0 < m.bondOrder n.atom p)
    (hi : i < m.canonicalBondOrder n p) : (p,i) ∈ m.canonicalChildCopies n := by
  obtain ⟨b, hb, connects⟩ := (RawMolecule.bondOrder_pos_iff_exists_bond m distinct.symm).mp
    positive
  unfold RawMolecule.canonicalChildCopies
  apply AuthoritativeCIPRule6Scheduler.mem_eraseCanonicalParentCopy_of_fst_ne _ _ _ notParent
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  simp only [RawBond.connects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at connects
  rcases connects with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,distinct,hi]

/-- When an exterior path arrives at a real endpoint of a written double
bond, the edge back to its previously visited partner creates two distinct
occurrences. The return edge and the multiple-bond copy are both terminal.
The bond may be written in either direction and the rest of the graph is arbitrary. -/
theorem real_partner_return (m : RawMolecule) (ordinary : OrdinaryOrders m)
    (n : CanonicalBranchNode) (p : Nat) (distinct : p ≠ n.atom) (notParent : p ≠ n.parent)
    (doubleBond : m.bondOrder n.atom p = 2) (seen : p ∈ n.history)
    (real : n.forcedLeaf = false) :
    let closure : CanonicalBranchNode := ⟨p,n.atom,p :: n.history,
      .ringDuplicate (RawMolecule.canonicalHistoryDistance n p)⟩
    let multiple : CanonicalBranchNode := ⟨p,n.atom,p :: n.history,.multipleBondDuplicate n.depth⟩
    closure ∈ m.canonicalChildren n ∧ multiple ∈ m.canonicalChildren n ∧
      closure ≠ multiple ∧ m.canonicalChildren closure = [] ∧ m.canonicalChildren multiple = [] := by
  have order := (bond_order m ordinary n p).trans doubleBond
  have seed (i : Nat) (hi : i < 2) := child_seed m n p i distinct notParent
    (by rw [doubleBond]; decide) (by simpa only [order] using hi)
  dsimp only
  rw [expand m n real]
  refine ⟨List.mem_map.mpr ⟨(p,0),seed 0 (by decide),?_⟩,
    List.mem_map.mpr ⟨(p,1),seed 1 (by decide),rfl⟩,by simp,rfl,rfl⟩
  simp [child,seen]

private def realStep (n : CanonicalBranchNode) (a : Nat) : CanonicalBranchNode :=
  ⟨a,n.atom,a :: n.history,.realAtom⟩

private def nextReal? (m : RawMolecule) (n : CanonicalBranchNode) (a : Nat) :=
  (m.canonicalChildren n).find? fun c => c.atom == a && !c.forcedLeaf

private theorem fresh_step (m : RawMolecule) (h : OrdinaryOrders m) (n : CanonicalBranchNode)
    (a : Nat) (positive : 0 < m.bondOrder n.atom a) (fresh : a ∉ n.history)
    (here : n.atom ∈ n.history) (prev : n.parent ∈ n.history) (real : n.forcedLeaf = false) :
    nextReal? m n a = some (realStep n a) := by
  have seed := child_seed m n a 0 (fun e => fresh (e ▸ here)) (fun e => fresh (e ▸ prev))
    positive (by rwa [bond_order m h])
  have member : realStep n a ∈ m.canonicalChildren n := by
    rw [expand m n real]
    exact List.mem_map.mpr ⟨(a,0),seed,by simp [child,realStep,fresh]⟩
  have found : (nextReal? m n a).isSome := List.find?_isSome.mpr ⟨_,member,by simp [realStep,
    CanonicalBranchNode.forcedLeaf]⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp found
  have test := List.find?_some (p := fun c : CanonicalBranchNode => c.atom == a && !c.forcedLeaf) hv
  have mem := List.mem_of_find?_eq_some (show (m.canonicalChildren n).find? _ = some v from hv)
  have id := eq_of_beq (Bool.and_eq_true_iff.mp test).1
  have leaf : v.forcedLeaf = false := by simpa using (Bool.and_eq_true_iff.mp test).2
  have hist := m.canonicalChildren_history n v mem
  have parent := m.canonicalChildren_parent_eq n v mem
  rw [hv]
  cases v with
  | mk atom par path tag =>
    cases tag <;> simp_all [CanonicalBranchNode.forcedLeaf,realStep]

private theorem follow (m : RawMolecule) (h : OrdinaryOrders m) (xs : List Nat)
    (n : CanonicalBranchNode) (bonds : (n.atom :: xs).IsChain (fun a b => 0 < m.bondOrder a b))
    (simple : xs.Nodup) (fresh : ∀ a ∈ xs, a ∉ n.history)
    (here : n.atom ∈ n.history) (prev : n.parent ∈ n.history) (real : n.forcedLeaf = false) :
    xs.foldlM (nextReal? m) n = some (xs.foldl realStep n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨edge,chain⟩ := List.isChain_cons_cons.mp bonds
    obtain ⟨later,nodup⟩ := List.nodup_cons.mp simple
    rw [List.foldlM_cons, fresh_step m h n a edge (fresh a (by simp)) here prev real]
    simp only [List.foldl_cons]
    apply ih _ chain nodup _ (by simp [realStep]) (by simp [realStep,here]) rfl
    intro b hb
    simp only [realStep,List.mem_cons,not_or]
    exact ⟨fun eq => later (eq ▸ hb), fresh b (List.mem_cons_of_mem _ hb)⟩

private theorem fold_history (xs : List Nat) (n : CanonicalBranchNode) :
    (xs.foldl realStep n).history = xs.reverse ++ n.history := by
  induction xs generalizing n with
  | nil => rfl
  | cons a rest ih => simp [ih,realStep,List.append_assoc]

/-- From a single alkene endpoint, every simple exterior path on physical bonds
arrives at its opposite endpoint as a real atom and produces both terminal
copies of the start. The interior may have any length or additional bonds.
The incoming atom differs from the starting endpoint. -/
theorem simple_exterior_return (m : RawMolecule) (h : OrdinaryOrders m)
    (p s q : Nat) (interior : List Nat) (inBounds : p < m.atomCount)
    (simple : (p :: interior ++ [s,q]).Nodup)
    (bonds : (p :: interior ++ [s,q]).IsChain (fun a b => 0 < m.bondOrder a b))
    (axis : m.bondOrder q p = 2) :
    let hist := q :: s :: interior.reverse ++ [p]
    let far : CanonicalBranchNode := ⟨q,s,hist,.realAtom⟩
    RingChemicalPriority.occurrence? m (p :: interior ++ [s,q]) = some far ∧
      (⟨p,q,p :: hist,.ringDuplicate (RawMolecule.canonicalHistoryDistance far p)⟩ : CanonicalBranchNode)
        ∈ m.canonicalChildren far ∧
      (⟨p,q,p :: hist,.multipleBondDuplicate far.depth⟩ : CanonicalBranchNode) ∈ m.canonicalChildren far := by
  dsimp only
  obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp simple
  constructor
  · have rootGuard : (guard (p < m.atomCount) : Option Unit) = some () := by simp [guard,inBounds]
    have run := follow m h (interior ++ [s,q]) (canonicalCenterRoot p) bonds nodup
      (by intro a ha; simpa [canonicalCenterRoot] using (show a ≠ p from fun eq => fresh (eq ▸ ha)))
      (by simp [canonicalCenterRoot]) (by simp [canonicalCenterRoot]) rfl
    change ((guard (p < m.atomCount) : Option Unit) >>= fun _ =>
      (interior ++ [s,q]).foldlM (nextReal? m) (canonicalCenterRoot p)) = _
    rw [rootGuard]
    change (interior ++ [s,q]).foldlM (nextReal? m) (canonicalCenterRoot p) = _
    rw [run]
    simp [List.foldl_append,realStep,fold_history,canonicalCenterRoot]
  · have ret := real_partner_return m h
        (⟨q,s,q :: s :: interior.reverse ++ [p],.realAtom⟩ : CanonicalBranchNode) p
        (fun eq => fresh (by simp [eq])) (fun eq => fresh (by simp [eq])) axis (by simp) rfl
    exact ⟨ret.1,ret.2.1⟩

private def Related (q : Nat) (x y : CanonicalBranchNode) : Prop :=
  y.atom = x.atom ∧ y.parent = x.parent ∧ y.history = x.history ++ [q] ∧
    y.forcedLeaf = (x.forcedLeaf || x.atom == q)

private theorem related_child {q : Nat} {x y : CanonicalBranchNode} (h : Related q x y)
    (s : Nat × Nat) : Related q (child x s) (child y s) := by
  obtain ⟨atom,_,hist,_⟩ := h
  refine ⟨rfl,atom,by simp [child,hist],?_⟩
  by_cases multiple : s.2 = 0 <;> by_cases seen : s.1 ∈ x.history <;> by_cases hit : s.1 = q <;>
    simp_all [child,CanonicalBranchNode.forcedLeaf]

/-- At every depth, a ligand built after entering from q has exactly the
same occurrence tree as the fresh ligand with every occurrence of q cut to
a terminal copy. All other cycles and all multiple-bond copies are retained.
This proves what the two-end-core interpretation computes. -/
theorem partner_cut (m : RawMolecule) (ordinary : OrdinaryOrders m) (q fuel : Nat)
    (x y : CanonicalBranchNode) (atom : y.atom = x.atom) (parent : y.parent = x.parent)
    (history : y.history = x.history ++ [q])
    (leaf : y.forcedLeaf = (x.forcedLeaf || x.atom == q)) :
    tree m (fun _ => false) fuel y = tree m (· == q) fuel x := by
  induction fuel generalizing x y with
  | zero => simp [tree,atom]
  | succ fuel ih =>
    cases stopped : (x.forcedLeaf || x.atom == q) with
    | true => simp [tree,leaf,stopped,atom]
    | false =>
      have real : x.forcedLeaf = false := by simpa using (Bool.or_eq_false_iff.mp stopped).1
      have real' : y.forcedLeaf = false := leaf.trans stopped
      have copies : m.canonicalChildCopies y = m.canonicalChildCopies x := by
        simp only [RawMolecule.canonicalChildCopies,bond_order m ordinary,atom,parent]
      simp only [tree,Bool.or_false,real',stopped,Bool.false_eq_true,↓reduceIte,
        expand m y real',expand m x real,copies,List.map_map,atom]
      congr 1
      apply List.map_congr_left
      intro s _
      obtain ⟨ha,hp,hh,hl⟩ := related_child (q := q) (x := x) (y := y) ⟨atom,parent,history,leaf⟩ s
      exact ih _ _ ha hp hh hl

/-- The two starting nodes of an ordinary exterior ligand satisfy the
history relation without any assumption about the remainder of the graph. -/
theorem exterior_cut (m : RawMolecule) (ordinary : OrdinaryOrders m) (p q a fuel : Nat)
    (exterior : a ≠ q) :
    tree m (fun _ => false) fuel ⟨a,p,[a,p,q],.realAtom⟩ =
      tree m (· == q) fuel (RawMolecule.canonicalRoot p a) :=
  partner_cut m ordinary q fuel _ _ rfl rfl rfl (by simpa [RawMolecule.canonicalRoot,
    CanonicalBranchNode.forcedLeaf] using exterior)

/-- An exterior route witnesses a difference in the two trees exactly when
it reaches a real partner with at least one observable child before the
depth bound. Reaching a terminal duplicate cannot distinguish them. -/
def exposesPartner (m : RawMolecule) (q : Nat) : Nat → CanonicalBranchNode → Bool
  | 0, _ => false
  | fuel+1, n =>
    if n.forcedLeaf then false
    else if n.atom == q then !(m.canonicalChildren n).isEmpty
    else (m.canonicalChildren n).any (exposesPartner m q fuel)

theorem cut_invisible_iff (m : RawMolecule) (q fuel : Nat) (n : CanonicalBranchNode) :
    tree m (fun _ => false) fuel n = tree m (· == q) fuel n ↔ exposesPartner m q fuel n = false := by
  induction fuel generalizing n with
  | zero => simp [tree,exposesPartner]
  | succ fuel ih =>
    cases leaf : n.forcedLeaf with
    | true => simp [tree,exposesPartner,leaf]
    | false =>
      by_cases hit : n.atom = q
      · simp [tree,exposesPartner,leaf,hit]
      · simp [tree,exposesPartner,leaf,hit,List.map_inj_left,ih,List.any_eq_false]

theorem exterior_agreement_iff (m : RawMolecule) (ordinary : OrdinaryOrders m) (p q a fuel : Nat)
    (outside : a ≠ q) :
    tree m (fun _ => false) fuel ⟨a,p,[a,p,q],.realAtom⟩ =
      tree m (fun _ => false) fuel (RawMolecule.canonicalRoot p a) ↔
      exposesPartner m q fuel (RawMolecule.canonicalRoot p a) = false := by
  rw [exterior_cut m ordinary p q a fuel outside, eq_comm]
  exact cut_invisible_iff _ _ _ _

/-- Follow each written edge without cutting revisits. Extra copies of a
multiple bond remain terminal. A depth bound keeps the walk tree finite. -/
private def walkChild (n : CanonicalBranchNode) (s : Nat × Nat) : CanonicalBranchNode :=
  ⟨s.1,n.atom,s.1 :: n.history,if s.2 != 0 then .multipleBondDuplicate n.depth else .realAtom⟩

def walkTree (m : RawMolecule) : Nat → CanonicalBranchNode → Tree
  | 0,n => .node n.atom []
  | d+1,n => .node n.atom (if n.forcedLeaf then [] else
      (m.canonicalChildCopies n).map fun s => walkTree m d (walkChild n s))

/-- A repeated atom exactly on the boundary is allowed. Only expanding
a repeated occurrence strictly inside the observed ball can expose the cut. -/
def noInteriorReturn (m : RawMolecule) : Nat → CanonicalBranchNode → Bool
  | 0,_ | 1,_ => true
  | d+2,n => n.forcedLeaf || (m.canonicalChildCopies n).all fun s =>
      s.2 != 0 || (!n.history.contains s.1 && noInteriorReturn m (d+1) (walkChild n s))

/-- The atom-labelled occurrence tree agrees with unrestricted edge walks
through any depth before an interior return. Holds on arbitrary raw graphs,
including branched and fused graphs. This statement concerns atom labels,
not duplicate provenance or priority rules that inspect it. -/
theorem before_interior_return (m : RawMolecule) (d : Nat) (n : CanonicalBranchNode)
    (safe : noInteriorReturn m d n = true) :
    tree m (fun _ => false) d n = walkTree m d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    cases leaf : n.forcedLeaf with
    | true => simp [tree,walkTree,leaf]
    | false =>
      simp only [tree,walkTree,leaf,Bool.false_or,Bool.false_eq_true,if_false,expand m n leaf,
        List.map_map,Tree.node.injEq,true_and,List.map_inj_left,Function.comp_apply]
      intro s mem
      cases d with
      | zero => rfl
      | succ k =>
        have permitted := List.all_eq_true.mp
          (show (m.canonicalChildCopies n).all _ = true from by
            simpa only [noInteriorReturn,leaf,Bool.false_or] using safe) s mem
        by_cases copy : s.2 = 0
        · simp [copy] at permitted
          have same : child n s = walkChild n s := by simp [child,walkChild,copy,permitted.1]
          rw [same]
          exact ih _ permitted.2
        · have same : child n s = walkChild n s := by simp [child,walkChild,copy]
          rw [same]
          have terminal : (walkChild n s).forcedLeaf = true := by
            simp [walkChild,copy,CanonicalBranchNode.forcedLeaf]
          simp [tree,walkTree,terminal]

/-- Detect an observable difference caused by opening the first ring closure
along any walk. A closure with no outward children is invisible even when
it occurs strictly inside the truncation. -/
def exposesReturn (m : RawMolecule) : Nat → CanonicalBranchNode → Bool
  | 0,_ | 1,_ => false
  | d+2,n => !n.forcedLeaf && (m.canonicalChildCopies n).any fun s =>
    if s.2 != 0 then false else if n.history.contains s.1 then
      !(m.canonicalChildCopies (walkChild n s)).isEmpty
    else exposesReturn m (d+1) (walkChild n s)

/-- Necessary and sufficient for the *entire* truncated atom-labelled trees
to agree. Their first visible difference must lie below a repeated occurrence.
Distinct trees can still give the same atomic-number priority. -/
theorem walk_agreement_iff (m : RawMolecule) (d : Nat) (n : CanonicalBranchNode) :
    tree m (fun _ => false) d n = walkTree m d n ↔ exposesReturn m d n = false := by
  induction d generalizing n with
  | zero => simp [tree,walkTree,exposesReturn]
  | succ d ih =>
    cases d with
    | zero => exact iff_of_true (before_interior_return _ _ _ rfl) rfl
    | succ k =>
      cases leaf : n.forcedLeaf with
      | true => simp [tree,walkTree,exposesReturn,leaf]
      | false =>
        simp only [tree,walkTree,leaf,Bool.false_or,Bool.false_eq_true,if_false,expand m n leaf,
          List.map_map,Tree.node.injEq,true_and,List.map_inj_left,Function.comp_apply,
          exposesReturn,Bool.not_false,Bool.true_and,List.any_eq_false]
        apply forall_congr'
        intro s
        apply forall_congr'
        intro _
        by_cases copy : s.2 = 0
        · by_cases seen : s.1 ∈ n.history
          · simp [child,walkChild,copy,seen,CanonicalBranchNode.forcedLeaf]
          · have same : child n s = walkChild n s := by simp [child,walkChild,copy,seen]
            simpa [same,copy,seen,tree,walkTree] using ih (walkChild n s)
        · simp [child,walkChild,copy,CanonicalBranchNode.forcedLeaf]

end TetraStereo.Engine.RingEndocyclicCoreCut

assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.real_partner_return
assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.partner_cut
assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.exterior_agreement_iff
assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.simple_exterior_return
assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.before_interior_return
assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.walk_agreement_iff
