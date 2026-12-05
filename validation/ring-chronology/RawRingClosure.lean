import TetraStereo.Engine.RingEndocyclicCoreCut

/-! An outward traversal of a written simple cycle ends at a terminal copy
of its construction root. Every intermediate occurrence retains the exact
physical history. The rest of the molecular graph is unrestricted. -/
namespace RawRingClosure
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open private child child_seed expand nextReal? realStep fold_history from TetraStereo.Engine.RingEndocyclicCoreCut

def Linked (m : RawMolecule) (a b : Nat) := ∃ bond ∈ m.bonds, bond.connects a b = true

theorem linked_comm {m a b} (h : Linked m a b) : Linked m b a := by
  obtain ⟨e,he,c⟩ := h
  exact ⟨e,he,by simpa [RawBond.connects,Bool.or_comm] using c⟩

private theorem edge_zero (m : RawMolecule) (n : CanonicalBranchNode) (a : Nat)
    (edge : Linked m n.atom a) (distinct : a ≠ n.atom) (forward : a ≠ n.parent) :
    (a,0) ∈ m.canonicalChildCopies n := by
  have pos := (m.bondOrder_pos_iff_exists_bond distinct.symm).mpr edge
  apply child_seed m n a 0 distinct forward pos
  unfold canonicalBondOrder
  split
  · split <;> first | decide | exact pos
  · exact pos

private theorem fresh_step {m n a} (edge : Linked m n.atom a) (fresh : a ∉ n.history)
    (here : n.atom ∈ n.history) (prev : n.parent ∈ n.history) (live : n.forcedLeaf = false) :
    nextReal? m n a = some (realStep n a) := by
  have seed := edge_zero m n a edge (fun e => fresh (e ▸ here)) (fun e => fresh (e ▸ prev))
  have mem : realStep n a ∈ m.canonicalChildren n := by
    rw [expand m n live]
    exact List.mem_map.mpr ⟨(a,0),seed,by simp [child,realStep,fresh]⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨realStep n a,mem,by simp [realStep,CanonicalBranchNode.forcedLeaf]⟩ :
      (nextReal? m n a).isSome)
  have test := List.find?_some (p := fun c : CanonicalBranchNode => c.atom == a && !c.forcedLeaf) hv
  have hit := List.mem_of_find?_eq_some (show (m.canonicalChildren n).find? _ = some v from hv)
  have id := eq_of_beq (Bool.and_eq_true_iff.mp test).1
  have tag : v.forcedLeaf = false := by simpa using (Bool.and_eq_true_iff.mp test).2
  have hist := m.canonicalChildren_history n v hit
  have par := m.canonicalChildren_parent_eq n v hit
  unfold nextReal?
  rw [hv]
  cases v with
  | mk atom parent path kind => cases kind <;> simp_all [CanonicalBranchNode.forcedLeaf,realStep]

private theorem follow {m : RawMolecule} (xs : List Nat) (n : CanonicalBranchNode)
    (edges : (n.atom :: xs).IsChain (Linked m)) (simple : xs.Nodup)
    (fresh : ∀ a ∈ xs, a ∉ n.history) (here : n.atom ∈ n.history)
    (prev : n.parent ∈ n.history) (live : n.forcedLeaf = false) :
    xs.foldlM (nextReal? m) n = some (xs.foldl realStep n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨edge,chain⟩ := List.isChain_cons_cons.mp edges
    obtain ⟨later,nodup⟩ := List.nodup_cons.mp simple
    rw [List.foldlM_cons,fresh_step edge (fresh a (by simp)) here prev live]
    simp only [List.foldl_cons]
    apply ih _ chain nodup _ (by simp [realStep]) (by simp [realStep,here]) rfl
    intro b hb
    simp only [realStep,List.mem_cons,not_or]
    exact ⟨fun eq => later (eq ▸ hb),fresh b (List.mem_cons_of_mem _ hb)⟩

/-- A simple bonded itinerary from the construction root is traversed
entirely through real occurrences with its full history retained. -/
theorem real_itinerary (m : RawMolecule) (p : Nat) (xs : List Nat) (inside : p < m.atomCount)
    (simple : (p :: xs).Nodup) (edges : (p :: xs).IsChain (Linked m)) :
    RingChemicalPriority.occurrence? m (p :: xs) = some (xs.foldl realStep (canonicalCenterRoot p)) := by
  obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp simple
  have run := follow (m := m) xs (canonicalCenterRoot p) edges nodup
    (by intro a ha; simpa [canonicalCenterRoot] using (show a ≠ p from fun e => fresh (e ▸ ha)))
    (by simp [canonicalCenterRoot]) (by simp [canonicalCenterRoot]) rfl
  change ((guard (p < m.atomCount) : Option Unit) >>= fun _ =>
    xs.foldlM (nextReal? m) (canonicalCenterRoot p)) = _
  have ok : (guard (p < m.atomCount) : Option Unit) = some () := by simp [guard,inside]
  rw [ok]
  exact run

/-- A molecule may carry extra bonds and other cycles. The actual occurrence
reader follows this simple itinerary through real nodes. On the last bond
the root has duplicate distance zero and its occurrence has no children. -/
theorem cycle_return (m : RawMolecule) (p : Nat) (middle : List Nat) (s q : Nat)
    (inside : p < m.atomCount) (simple : (p :: middle ++ [s,q]).Nodup)
    (bonds : (p :: middle ++ [s,q]).IsChain (Linked m)) (closing : Linked m q p) :
    let hist := q :: s :: middle.reverse ++ [p]
    let far : CanonicalBranchNode := ⟨q,s,hist,.realAtom⟩
    let copy : CanonicalBranchNode := ⟨p,q,p :: hist,.ringDuplicate 0⟩
    RingChemicalPriority.occurrence? m (p :: middle ++ [s,q]) = some far ∧
      copy ∈ m.canonicalChildren far ∧ m.canonicalChildren copy = [] ∧
      copy.depth = middle.length + 3 := by
  dsimp only
  have fresh := (List.nodup_cons.mp simple).1
  have pq : p ≠ q := fun e => fresh (by simp [e])
  have ps : p ≠ s := fun e => fresh (by simp [e])
  constructor
  · have run := real_itinerary m p (middle ++ [s,q]) inside simple bonds
    simpa [List.foldl_append,realStep,fold_history,canonicalCenterRoot] using run
  · let far : CanonicalBranchNode := ⟨q,s,q :: s :: middle.reverse ++ [p],.realAtom⟩
    have seed := edge_zero m far p closing pq ps
    refine ⟨?_,rfl,by simp [CanonicalBranchNode.depth]⟩
    change _ ∈ m.canonicalChildren far
    rw [expand m far rfl]
    exact List.mem_map.mpr ⟨(p,0),seed,by simp [child,far,canonicalHistoryDistance,firstNatIndex?]⟩

end RawRingClosure
assert_kernel_only RawRingClosure.cycle_return
