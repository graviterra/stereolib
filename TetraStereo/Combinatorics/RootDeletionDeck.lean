import Mathlib.Data.Multiset.Bind

/-! Root deletion in a simple-path occurrence tree, and the inverse multiplicity
calculation for the deck of entries into the components left by deletion.
An adjacency list gives the sibling order only to make the local tree identity
literal; the assembly calculation uses unordered multisets. -/

namespace TetraStereo.Combinatorics.RootDeletionDeck

variable {V L : Type} [DecidableEq V]

/-- Each bit represents one ancestor, in order from the construction root.
The immediate parent is omitted; true bits are precisely the return targets. -/
inductive Tree (Color : Type)
  | node (color : Color) (returns : List Bool) (children : List (Tree Color))

def cut (adj : V → List V) (r : V) (v : V) : List V :=
  (adj v).filter (fun w => decide (w ≠ r))

def fresh (adj : V → List V) (seen : List V) (v : V) : List V :=
  (adj v).filter (fun w => decide (w ∉ seen))

def mask (adj : V → List V) (older : List V) (v : V) : List Bool :=
  older.map (fun w => decide (w ∈ adj v))

/-- The tree of all simple path extensions through the given number of levels.
At a complete expansion, fuel at least the graph order suffices. -/
def observe (adj : V → List V) (label : V → L) :
    Nat → List V → V → Tree L
  | 0, past, v => .node (label v) (mask adj past.dropLast v) []
  | n + 1, past, v =>
    .node (label v) (mask adj past.dropLast v)
      ((fresh adj (past ++ [v]) v).map (observe adj label n (past ++ [v])))

/-- Peel the external root from an observation alone, without vertex IDs. The
entry is always a contact, while at a deeper node its first bit marks contact. -/
def peel : Nat → Bool → Tree L → Tree (L × Bool)
  | 0, entry, .node z bits _ => .node (z, entry || bits.headD false) bits.tail []
  | n + 1, entry, .node z bits cs =>
    .node (z, entry || bits.headD false) bits.tail (cs.map (peel n false))

private theorem fresh_cut (adj : V → List V) (r v : V) (seen : List V) :
    fresh adj (r :: seen) v = fresh (cut adj r) seen v := by
  simp [fresh, cut, List.filter_filter, Bool.and_comm]

private theorem mask_cut (adj : V → List V) (r v : V) (xs : List V) (h : r ∉ xs) :
    mask adj xs v = mask (cut adj r) xs v := by
  apply List.map_congr_left
  intro x hx
  have ne : x ≠ r := fun e => h (e ▸ hx)
  simp [cut, ne]

private theorem fields (adj : V → List V) (r v : V) (p : List V)
    (hr : r ∉ p) (he : p = [] → r ∈ adj v) :
    let bits := mask adj (r :: p).dropLast v
    (p.isEmpty || bits.headD false, bits.tail) =
      (decide (r ∈ adj v), mask (cut adj r) p.dropLast v) := by
  cases p with
  | nil => simp [mask, he rfl]
  | cons x xs =>
    have hs : r ∉ (x :: xs).dropLast := fun h => hr ((x :: xs).dropLast_subset h)
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    change (false || (decide (r ∈ adj v) :: _).headD false,
            (decide (r ∈ adj v) :: mask adj (x :: xs).dropLast v).tail) = _
    simpa using mask_cut adj r v (x :: xs).dropLast hs

/-- Exact peeling at every finite depth. The entry has the deleted vertex
as its omitted parent. Later occurrences read the corresponding return bit. -/
theorem peel_observe (adj : V → List V) (label : V → L) (r : V) (n : Nat)
    (p : List V) (v : V) (hr : r ∉ p) (hv : r ≠ v) (he : p = [] → r ∈ adj v) :
    peel n p.isEmpty (observe adj label n (r :: p) v) =
      observe (cut adj r) (fun x => (label x, decide (r ∈ adj x))) n p v := by
  induction n generalizing p v
  all_goals
    have hlocal := fields adj r v p hr he
    have hmark := congrArg Prod.fst hlocal
    have htail := congrArg Prod.snd hlocal
    dsimp only at hmark htail
  case zero => simp only [observe, peel, hmark, htail]
  case succ n ih =>
    simp only [observe, peel, hmark, htail, List.cons_append, List.map_map, fresh_cut]
    congr 1
    apply List.map_congr_left
    intro w hw
    have hwne : w ≠ r := by
      have hm := (List.mem_filter.mp hw).1
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have noRoot : r ∉ p ++ [v] := by simp [hr, hv]
    have nonempty : p ++ [v] ≠ [] := by simp
    have hflag : (p ++ [v]).isEmpty = false := by cases p <;> rfl
    simpa only [Function.comp_apply, hflag] using
      ih (p ++ [v]) w noRoot (Ne.symm hwne) (fun h => (nonempty h).elim)

/-- The fresh port case on an undirected graph, with no auxiliary path
conditions exposed to the caller. -/
theorem peel_port (adj : V → List V) (label : V → L) (r v : V) (n : Nat)
    (distinct : r ≠ v) (backEdge : r ∈ adj v) :
    peel n true (observe adj label n [r] v) =
      observe (cut adj r) (fun x => (label x, decide (r ∈ adj x))) n [] v :=
  peel_observe adj label r n [] v (by simp) distinct (fun _ => backEdge)

section Deck

variable {Component Entry : Type*} [DecidableEq Component]

/-- One child observation for every contact in every component copy. -/
def deck (entries : Component → Multiset Entry) (components : Multiset Component) :
    Multiset Entry := (components.map entries).join

/-- After identifying the marked component behind each entry, its multiplicity
is its number of copies times its number of contacts. The hypothesis is the
smaller-graph induction step, and permits repeated equivalent entries. -/
theorem classified_count (entries : Component → Multiset Entry) (owner : Entry → Component)
    (correct : ∀ c e, e ∈ entries c → owner e = c) (components : Multiset Component)
    (c : Component) :
    ((deck entries components).map owner).count c =
      components.count c * (entries c).card := by
  induction components using Multiset.induction with
  | empty => simp [deck]
  | cons d s ih =>
    have hm : (entries d).map owner = Multiset.replicate (entries d).card d := by
      rw [← Multiset.map_const' (entries d) d]
      exact Multiset.map_congr rfl (correct d)
    simp only [deck] at ih
    simp only [deck, Multiset.map_cons, Multiset.join_cons, Multiset.map_add,
      Multiset.count_add, hm, Multiset.count_replicate, ih]
    by_cases h : c = d
    · subst d
      simp [Nat.add_mul, Nat.add_comm]
    · simp [h, Ne.symm h, Multiset.count_cons_of_ne]

/-- Division reconstructs the number of copies of any marked component type. -/
theorem recover_count (entries : Component → Multiset Entry) (owner : Entry → Component)
    (correct : ∀ c e, e ∈ entries c → owner e = c) (components : Multiset Component)
    (c : Component) (contacts : 0 < (entries c).card) :
    ((deck entries components).map owner).count c / (entries c).card = components.count c := by
  rw [classified_count entries owner correct, Nat.mul_div_cancel _ contacts]

/-- Equal child observations reconstruct exactly the same multiset of marked
components, with no bound on the number of contacts or repeated components. -/
theorem deck_injective (entries : Component → Multiset Entry) (owner : Entry → Component)
    (correct : ∀ c e, e ∈ entries c → owner e = c)
    (contacts : ∀ c, 0 < (entries c).card) : Function.Injective (deck entries) := by
  intro s t h
  apply Multiset.ext.mpr
  intro c
  rw [← recover_count entries owner correct s c (contacts c),
      ← recover_count entries owner correct t c (contacts c), h]

/-- The well-founded reconstruction step on isomorphism classes. A state is a
rooted coloured graph type; a component is a marked graph type with the entry
forgotten. The two geometric interfaces are explicit: the root colour and
component multiset determine the state (`assemble`), and equal observations
give equal root colours and multisets of peeled child observations (`read`).
The latter uses `peel_port` for graph paths. Injectivity of observations on
smaller graphs is derived by induction, not assumed. -/
theorem reconstruction_induction {State Color Observation : Type*}
    (size : State → Nat) (color : State → Color) (components : State → Multiset Component)
    (entries : Component → Multiset State) (forget : State → Component)
    (observeState : State → Observation)
    (correct : ∀ c s, s ∈ entries c → forget s = c)
    (contacts : ∀ c, 0 < (entries c).card)
    (smaller : ∀ g s, s ∈ deck entries (components g) → size s < size g)
    (assemble : ∀ g h, color g = color h → components g = components h → g = h)
    (read : ∀ g h, observeState g = observeState h → color g = color h ∧
      (deck entries (components g)).map observeState =
        (deck entries (components h)).map observeState) :
    Function.Injective observeState := by
  classical
  have bounded (n : Nat) : ∀ g h, size g < n → size h < n →
      observeState g = observeState h → g = h := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro g h hg hh same
      obtain ⟨colors, children⟩ := read g h same
      apply assemble g h colors
      apply deck_injective entries forget correct contacts
      let inverse (o : Observation) : State :=
        if found : ∃ s, size s < n ∧ observeState s = o then found.choose else g
      have recover (s : State) (hs : size s < n) : inverse (observeState s) = s := by
        have found : ∃ t, size t < n ∧ observeState t = observeState s := ⟨s, hs, rfl⟩
        unfold inverse
        rw [dif_pos found]
        exact ih _ s found.choose_spec.1 hs found.choose_spec.2
      have undo (x : State) (hx : size x < n + 1) :
          ((deck entries (components x)).map observeState).map inverse =
            deck entries (components x) := by
        rw [Multiset.map_map]
        calc
          _ = (deck entries (components x)).map id := by
            apply Multiset.map_congr rfl
            intro s hs
            have lt := smaller x s hs
            exact recover s (by omega)
          _ = _ := Multiset.map_id _
      rw [← undo g hg, ← undo h hh, children]
  intro g h eq
  exact bounded (max (size g) (size h) + 1) g h (by omega) (by omega) eq

end Deck

end TetraStereo.Combinatorics.RootDeletionDeck
