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

end TetraStereo.Engine.RingEndocyclicCoreCut

assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.partner_cut
assert_kernel_only TetraStereo.Engine.RingEndocyclicCoreCut.exterior_agreement_iff
