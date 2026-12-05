import RawRingClosure
import TetraStereo.Engine.RingAxisCut

/-! Exact connected-component semantics for the production bounded search after deleting a vertex. -/
namespace RawAvoidingComponent
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RawRingClosure
private theorem mem_eraseDups_iff (atom : Nat) (values : List Nat) :
    atom ∈ values.eraseDups ↔ atom ∈ values := by
  cases values with
  | nil => simp
  | cons head tail =>
      rw [List.eraseDups_cons]
      by_cases same : atom = head
      · subst head
        simp
      · have filtered := mem_eraseDups_iff atom (tail.filter fun next => !next == head)
        simpa [same] using filtered
termination_by values.length
decreasing_by
  have filtered := List.length_filter_le (fun next => !next == head) tail
  simpa using Nat.lt_succ_of_le filtered

def Step (m : RawMolecule) (p a b : Nat) := Linked m a b ∧ b ≠ p
abbrev Reaches (m : RawMolecule) (p q : Nat) := Relation.ReflTransGen (Step m p) q

private def neighbor (p a : Nat) (e : RawBond) :=
  if e.source == a && e.target != p then some e.target
  else if e.target == a && e.source != p then some e.source else none

private theorem neighbor_iff (p a b : Nat) (e : RawBond) :
    neighbor p a e = some b ↔ e.connects a b ∧ b ≠ p := by
  unfold neighbor RawBond.connects
  split_ifs <;> simp_all <;> grind

private def fresh (m : RawMolecule) (p : Nat) (front seen : List Nat) :=
  ((front.flatMap fun a => m.bonds.filterMap (neighbor p a)).filter fun b => !seen.contains b).eraseDups

private theorem fresh_iff {m p front seen b} :
    b ∈ fresh m p front seen ↔ b ∉ seen ∧ ∃ a ∈ front, Step m p a b := by
  simp only [fresh,mem_eraseDups_iff,List.mem_filter,List.mem_flatMap,List.mem_filterMap,
    neighbor_iff, Bool.not_eq_true',List.contains_eq_mem, decide_eq_false_iff_not]
  unfold Step Linked
  grind

private theorem saturate {m : RawMolecule} (well : m.WellFormed) {p q : Nat} (fuel : Nat)
    (front seen : List Nat) (budget : m.atomCount < fuel+seen.toFinset.card)
    (sub : front ⊆ seen) (bounded : ∀ a ∈ seen, a < m.atomCount) (seed : q ∈ seen)
    (sound : ∀ a ∈ seen, Reaches m p q a)
    (closed : ∀ a ∈ seen, a ∉ front → ∀ b, Step m p a b → b ∈ seen) :
    ∀ a, a ∈ m.reachableAvoiding fuel p front seen ↔ Reaches m p q a := by
  induction fuel generalizing front seen with
  | zero =>
    have cap : seen.toFinset.card ≤ (Finset.range m.atomCount).card :=
      Finset.card_le_card (fun a ha => Finset.mem_range.mpr (bounded a (by simpa using ha)))
    simp at cap
    omega
  | succ fuel ih =>
    cases front with
    | nil =>
      intro a
      change a ∈ seen ↔ _
      refine ⟨sound a,?_⟩
      intro path
      induction path with
      | refl => exact seed
      | tail _ step prev => exact closed _ prev (by simp) _ step
    | cons x xs =>
      let next := fresh m p (x::xs) seen
      change ∀ a, a ∈ m.reachableAvoiding fuel p next (seen++next) ↔ _
      have cover (a) (ha : a ∈ seen) (b) (step : Step m p a b) : b ∈ seen++next := by
        by_cases mem : b ∈ seen
        · simp [mem]
        by_cases active : a ∈ x::xs
        · exact List.mem_append_right _ (fresh_iff.mpr ⟨mem,a,active,step⟩)
        exact List.mem_append_left _ (closed a ha active b step)
      cases hn : next with
      | nil =>
        rw [List.append_nil]
        have stop : m.reachableAvoiding fuel p [] seen = seen := by cases fuel <;> rfl
        rw [stop]
        intro a
        refine ⟨sound a,?_⟩
        intro path
        induction path with
        | refl => exact seed
        | tail _ step prev => simpa [hn] using cover _ prev _ step
      | cons u us =>
        have hu : u ∈ next := hn ▸ List.mem_cons_self
        have growth : seen.toFinset.card < (seen++next).toFinset.card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp,?_⟩
          intro eq
          have hit : u ∈ (seen++next).toFinset := by simp [hu]
          rw [← eq] at hit
          exact (fresh_iff.mp hu).1 (by simpa using hit)
        rw [← hn]
        apply ih next (seen++next) (by omega) (by simp)
        · intro a ha
          rcases List.mem_append.mp ha with old|new
          · exact bounded _ old
          obtain ⟨_,v,_,⟨e,he,edge⟩,_⟩ := fresh_iff.mp new
          obtain ⟨src,dst,_⟩ := well e he
          simp [RawBond.connects] at edge
          grind
        · exact List.mem_append_left _ seed
        · intro a ha
          rcases List.mem_append.mp ha with old|new
          · exact sound _ old
          obtain ⟨_,v,hv,step⟩ := fresh_iff.mp new
          exact (sound _ (sub hv)).tail step
        · intro a ha inactive b step
          exact cover a ((List.mem_append.mp ha).resolve_right inactive) b step

/-- The production search returns exactly the atoms connected to its seed without
entering the blocked atom. It is exhaustive at the actual production fuel. -/
theorem search {m : RawMolecule} (well : m.WellFormed) (p q : Nat) (inside : q < m.atomCount) (v : Nat) :
    v ∈ m.reachableAvoiding (m.atomCount+1) p [q] [q] ↔ Reaches m p q v :=
  saturate well _ [q] [q] (by simp) (by simp) (by simpa using inside) (by simp)
    (by simp [Reaches,Relation.ReflTransGen.refl]) (by simp) v

/-- A cut accepts precisely when the seed differs from the blocked endpoint and
no other neighbour of that endpoint belongs to the seed's component.
On bonded endpoints this is the usual undirected bridge criterion. -/
theorem partition_iff {m : RawMolecule} (well : m.WellFormed) {p q : Nat}
    (inside : q < m.atomCount) :
    (RingAxisCut.partition? m p q).isSome = true ↔
      q ≠ p ∧ ∀ x, Linked m p x → Reaches m p q x → x = q := by
  let r := m.reachableAvoiding (m.atomCount+1) p [q] [q]
  have exactSearch (v) : v ∈ r ↔ Reaches m p q v := search well p q inside v
  have seed : q ∈ r := (exactSearch q).mpr .refl
  have accept : (RingAxisCut.partition? m p q).isSome = true ↔
      p ∉ r ∧ ∀ e ∈ m.bonds, RingAxisCut.crossesOnlyAt r p q e = true := by
    change ((do
      guard (!r.contains p && r.contains q && m.bonds.all (RingAxisCut.crossesOnlyAt r p q))
      pure r) : Option (List Nat)).isSome = true ↔ _
    simp [guard,seed]
    split <;> simp_all
  rw [accept]
  have cross (e : RawBond) : RingAxisCut.crossesOnlyAt r p q e = true ↔
      ((e.source ∈ r ↔ e.target ∈ r) ∨ (e.source = p ∧ e.target = q)) ∨
        (e.source = q ∧ e.target = p) := by
    simp [RingAxisCut.crossesOnlyAt,List.contains_eq_mem]
  constructor
  · rintro ⟨hp,allEdges⟩
    refine ⟨fun eq => hp (eq ▸ seed),?_⟩
    rintro x ⟨e,he,edge⟩ path
    have hx := (exactSearch x).mpr path
    have rule := (cross e).mp (allEdges e he)
    simp [RawBond.connects] at edge
    grind
  · rintro ⟨ne,only⟩
    have hp : p ∉ r := by
      intro hit
      have path := (exactSearch p).mp hit
      cases path with
      | refl => exact ne rfl
      | tail _ step => exact step.2 rfl
    refine ⟨hp,?_⟩
    intro e he
    apply (cross e).mpr
    have edge : Linked m e.source e.target := ⟨e,he,by simp [RawBond.connects]⟩
    have propagate {u v} (bond : Linked m u v) (hu : u ∈ r) (hv : v ∉ r) :
        v = p ∧ u = q := by
      have stop : v = p := by
        by_contra off
        exact hv ((exactSearch v).mpr (((exactSearch u).mp hu).tail ⟨bond,off⟩))
      exact ⟨stop,only u (stop ▸ linked_comm bond) ((exactSearch u).mp hu)⟩
    by_cases hs : e.source ∈ r <;> by_cases ht : e.target ∈ r
    · exact Or.inl (Or.inl ⟨fun _ => ht, fun _ => hs⟩)
    · exact Or.inr (propagate edge hs ht).symm
    · exact Or.inl (Or.inr (propagate (linked_comm edge) ht hs))
    · exact Or.inl (Or.inl (by simp [hs,ht]))

/-- A vertex colouring that changes only across the proposed axis certifies
the computed partition, including for a graph with other disconnected pieces. -/
theorem partition_of_separator {m : RawMolecule} (well : m.WellFormed) {p q : Nat}
    (inside : q < m.atomCount) (side : Nat → Prop) (hp : ¬side p) (hq : side q)
    (edges : ∀ e ∈ m.bonds, (e.source = p ∧ e.target = q) ∨
      (e.target = p ∧ e.source = q) ∨ (side e.source ↔ side e.target)) :
    (RingAxisCut.partition? m p q).isSome = true := by
  have rule {a b} (link : Linked m a b) :
      (a = p ∧ b = q) ∨ (b = p ∧ a = q) ∨ (side a ↔ side b) := by
    obtain ⟨e,he,conn⟩ := link
    have h := edges e he
    simp [RawBond.connects] at conn
    grind
  apply (partition_iff well inside).mpr
  refine ⟨fun h => hp (h ▸ hq),?_⟩
  intro x bond path
  have hx : side x := by
    clear bond
    induction path with
    | refl => exact hq
    | tail _ step prev =>
      obtain ⟨link,off⟩ := step
      rcases rule link with ⟨_,rfl⟩ | ⟨rfl,_⟩ | same
      · exact hq
      · contradiction
      · exact same.mp prev
  rcases rule bond with h | h | h <;> grind

/-- Follow a written chain in either direction after deleting an atom. -/
theorem chain_reaches {m : RawMolecule} {p : Nat} (xs : List Nat)
    (chain : xs.IsChain (Linked m)) (off : p ∉ xs) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) : Reaches m p a b := by
  induction xs using List.twoStepInduction generalizing a b with
  | nil => simp at ha
  | singleton u => simp_all [Reaches,Relation.ReflTransGen.refl]
  | cons_cons u v tail _ ih =>
    obtain ⟨link,rest⟩ := List.isChain_cons_cons.mp chain
    have safe : p ≠ u ∧ p ∉ v::tail := by simpa using off
    have into : Step m p u v := ⟨link,fun eq => safe.2 (eq ▸ List.mem_cons_self)⟩
    have back : Step m p v u := ⟨linked_comm link,Ne.symm safe.1⟩
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact .refl
    · exact (Relation.ReflTransGen.single into).trans (ih v rest safe.2 List.mem_cons_self inB)
    · exact (ih v rest safe.2 inA List.mem_cons_self).tail back
    · exact ih v rest safe.2 inA inB

end RawAvoidingComponent
assert_kernel_only RawAvoidingComponent.search
assert_kernel_only RawAvoidingComponent.partition_iff
assert_kernel_only RawAvoidingComponent.partition_of_separator
assert_kernel_only RawAvoidingComponent.chain_reaches
