import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import TetraStereo.Certificate.CanonicalSphereKey
import TetraStereo.KernelOnly

/-! # First-return pruning of a finite occurrence tree

A node label may retain the original atom identity, nuclear charge and
occurrence kind. The caller supplies a mark for a real occurrence of the
opposite endpoint and an additive weight for the observations. Pruning keeps
the marked node's label, removes its children and stops there. Closure and
multiple-bond duplicates already represented by leaves contribute no lost
descendants. Applying this tree model to a chemical reader requires a
separate identification of its two traversal trees with this operation.
-/

namespace TetraStereo.Combinatorics.FirstReturnPruning

open TetraStereo.Certificate.CanonicalSphereKey (HTree)

variable {A M : Type*}

mutual
/-- Keep the label of a marked node and discard its outgoing branches. -/
def prune (mark : A → Bool) : HTree A → HTree A
  | .node a cs => .node a (if mark a then [] else pruneForest mark cs)
def pruneForest (mark : A → Bool) : List (HTree A) → List (HTree A)
  | [] => []
  | t :: ts => prune mark t :: pruneForest mark ts
end

private theorem pruneForest_map (mark : A → Bool) (ts : List (HTree A)) :
    pruneForest mark ts = ts.map (prune mark) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [pruneForest, ih]

abbrev Hit (A : Type*) := List Nat × HTree A

mutual
/-- Each first hit is returned with its root-relative child-index address
and the untouched subtree rooted there. Traversal never enters that subtree. -/
def firstHits (mark : A → Bool) : HTree A → List (Hit A)
  | .node a cs => if mark a then [([], .node a cs)] else forestHits mark cs 0
def forestHits (mark : A → Bool) : List (HTree A) → Nat → List (Hit A)
  | [], _ => []
  | t :: ts, i => ((firstHits mark t).map fun h => (i :: h.1, h.2)) ++
      forestHits mark ts (i+1)
end

/-- The path ends at a marked subtree and every strict ancestor on it is
unmarked. Indices refer to the original ordering of child occurrences. -/
def FirstHitAt (mark : A → Bool) : List Nat → HTree A → HTree A → Prop
  | [], .node a cs, u => mark a = true ∧ u = .node a cs
  | i::p, .node a cs, u =>
      mark a = false ∧ ∃ c, cs[i]? = some c ∧ FirstHitAt mark p c u

private theorem locate_forest (mark : A → Bool) (ts : List (HTree A)) (i : Nat)
    {h : Hit A} (hh : h ∈ forestHits mark ts i) :
    ∃ k c p, ts[k]? = some c ∧ h.1 = (i+k)::p ∧ (p,h.2) ∈ firstHits mark c := by
  induction ts generalizing i with
  | nil => simp [forestHits] at hh
  | cons t ts ih =>
    rw [forestHits, List.mem_append] at hh
    rcases hh with front | later
    · obtain ⟨⟨p,u⟩, mem, rfl⟩ := List.mem_map.mp front
      exact ⟨0,t,p,rfl,by simp,mem⟩
    · obtain ⟨k,c,p,hk,addr,mem⟩ := ih (i+1) later
      rw [show i+1+k=i+(k+1) by omega] at addr
      exact ⟨k+1,c,p,by simpa using hk,addr,mem⟩

/-- Every enumerated contribution carries its genuine first-hit address and
the original subtree at that address. -/
theorem firstHits_sound (mark : A → Bool) (t : HTree A) {h : Hit A}
    (hh : h ∈ firstHits mark t) : FirstHitAt mark h.1 t h.2 := by
  induction t using HTree.induction generalizing h with
  | step a cs ih =>
    cases hm : mark a with
    | true =>
      simp only [firstHits, hm, if_true, List.mem_singleton] at hh
      subst h
      exact ⟨hm,rfl⟩
    | false =>
      simp only [firstHits, hm, Bool.false_eq_true, if_false] at hh
      obtain ⟨k,c,p,hk,addr,mem⟩ := locate_forest mark cs 0 hh
      rw [Nat.zero_add] at addr
      rw [addr]
      exact ⟨hm,c,hk,ih c (List.mem_of_getElem? hk) mem⟩

private theorem enter_forest (mark : A → Bool) (ts : List (HTree A)) (offset i : Nat)
    {c u : HTree A} {p : List Nat} (idx : ts[i]? = some c) (hit : (p,u) ∈ firstHits mark c) :
    ((offset+i)::p,u) ∈ forestHits mark ts offset := by
  induction ts generalizing offset i with
  | nil => simp at idx
  | cons t ts ih =>
    rw [forestHits, List.mem_append]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at idx
      subst t
      exact Or.inl (List.mem_map.mpr ⟨(p,u),hit,rfl⟩)
    | succ i =>
      apply Or.inr
      have later := ih (offset+1) i (by simpa using idx)
      rwa [show offset+1+i=offset+(i+1) by omega] at later

/-- The enumeration captures every genuine first hit, even when multiple
distinct paths end at equal subtree values. -/
theorem mem_firstHits_iff (mark : A → Bool) (t u : HTree A) (p : List Nat) :
    (p,u) ∈ firstHits mark t ↔ FirstHitAt mark p t u := by
  constructor
  · exact firstHits_sound mark t
  · intro hit
    induction p generalizing t with
    | nil =>
      cases t with
      | node a cs =>
        obtain ⟨hm,rfl⟩ := hit
        simp [firstHits,hm]
    | cons i p ih =>
      cases t with
      | node a cs =>
        obtain ⟨hm,c,idx,hc⟩ := hit
        simp only [firstHits, hm, Bool.false_eq_true, if_false]
        simpa using enter_forest mark cs 0 i idx (ih c hc)

private theorem firstHitAt_no_extension (mark : A → Bool) (p : List Nat) (i : Nat)
    (q : List Nat) (t u v : HTree A) (hit : FirstHitAt mark p t u) :
    ¬ FirstHitAt mark (p ++ i::q) t v := by
  induction p generalizing t with
  | nil =>
    cases t with
    | node a cs =>
      intro deeper
      exact Bool.false_ne_true (deeper.1.symm.trans hit.1)
  | cons j p ih =>
    cases t with
    | node a cs =>
      rintro ⟨_, c, hc, deep⟩
      obtain ⟨_, c', hc', earlier⟩ := hit
      have same : c' = c := Option.some.inj (hc'.symm.trans hc)
      subst c'
      exact ih c earlier deep

/-- No enumerated first-hit address is a proper prefix of another. -/
theorem firstHits_prefix_free (mark : A → Bool) (t : HTree A) {a b : Hit A}
    (ha : a ∈ firstHits mark t) (hb : b ∈ firstHits mark t) (i : Nat) (q : List Nat) :
    b.1 ≠ a.1 ++ i::q := by
  intro he
  have deep := firstHits_sound mark t hb
  rw [he] at deep
  exact firstHitAt_no_extension mark _ i q _ _ _ (firstHits_sound mark t ha) deep

/-- Sum a label weight over one sphere. Zero is the root sphere. -/
def sphere [AddCommMonoid M] (w : A → M) : Nat → HTree A → M
  | 0, .node a _ => w a
  | n+1, .node _ cs => (cs.map (sphere w n)).sum

/-- A first-hit subtree contributes its own sphere at the residual radius,
provided the address has been passed strictly. -/
def contribution [AddCommMonoid M] (w : A → M) : Nat → Hit A → M
  | 0, _ => 0
  | n+1, ([], t) => sphere w (n+1) t
  | n+1, (_::p, t) => contribution w n (p,t)

theorem contribution_eq [AddCommMonoid M] (w : A → M) (n : Nat) (h : Hit A) :
    contribution w n h = if h.1.length < n then sphere w (n - h.1.length) h.2 else 0 := by
  rcases h with ⟨p,t⟩
  induction p generalizing n with
  | nil => cases n <;> simp [contribution]
  | cons i p ih => cases n <;> simp [contribution, ih]

private theorem forest_contributions [AddCommMonoid M] (mark : A → Bool) (w : A → M)
    (n i : Nat) (ts : List (HTree A)) :
    ((forestHits mark ts i).map (contribution w (n+1))).sum =
      (ts.map fun t => ((firstHits mark t).map (contribution w n)).sum).sum := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [forestHits, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.sum_cons, Function.comp_def, contribution, ih]

private theorem sum_components [AddCommMonoid M] {I : Type*} (items : List I)
    (a b c : I → M) (law : ∀ i ∈ items, a i + b i = c i) :
    (items.map a).sum + (items.map b).sum = (items.map c).sum := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← law x (by simp), ← ih (fun y hy => law y (by simp [hy]))]
    ac_rfl

/-- Exact all-spheres identity. Each removed occurrence is charged to the
first marked ancestor on its path, with no contribution from that ancestor's
own label. Multiset singleton weights retain every label and its multiplicity. -/
theorem sphere_prune_add_first_hits [AddCommMonoid M] (mark : A → Bool) (w : A → M)
    (t : HTree A) (n : Nat) :
    sphere w n (prune mark t) + ((firstHits mark t).map (contribution w n)).sum = sphere w n t := by
  induction t using HTree.induction generalizing n with
  | step a cs ih =>
    cases n with
    | zero => simp [prune, sphere, contribution]
    | succ n =>
      cases hm : mark a with
      | true => simp [prune, firstHits, hm, contribution, sphere]
      | false =>
        simp only [prune, firstHits, hm, Bool.false_eq_true, if_false, sphere,
          pruneForest_map, List.map_map, forest_contributions]
        exact sum_components cs _ _ _ (fun t ht => ih t ht n)

/-- Immediate child occurrences. -/
def kids : HTree A → List (HTree A)
  | .node _ cs => cs

private theorem sphere_leaf [AddCommMonoid M] (w : A → M) (t : HTree A)
    (leaf : kids t = []) {n : Nat} (hn : 0 < n) : sphere w n t = 0 := by
  cases t with
  | node a cs =>
    change cs = [] at leaf
    subst cs
    cases n with
    | zero => omega
    | succ n => simp [sphere]

private theorem sphere_one_pos (t : HTree A) (live : kids t ≠ []) :
    0 < sphere (fun _ => (1 : Nat)) 1 t := by
  cases t with
  | node a cs =>
    cases cs with
    | nil => exact False.elim (live rfl)
    | cons x xs => cases x; simp [sphere]

/-- If the first marked occurrence with children is at depth r, pruning
preserves all additive sphere readings through r and strictly decreases the
number of occurrences at r+1. Earlier marked leaves are harmless. -/
theorem first_affected_sphere [AddCommMonoid M] (mark : A → Bool) (t : HTree A) (r : Nat)
    (earlier : ∀ h ∈ firstHits mark t, h.1.length < r → kids h.2 = [])
    (live : ∃ h ∈ firstHits mark t, h.1.length = r ∧ kids h.2 ≠ []) :
    (∀ (w : A → M) (n : Nat), n ≤ r →
      sphere w n (prune mark t) = sphere w n t) ∧
    sphere (fun _ => (1 : Nat)) (r+1) (prune mark t) < sphere (fun _ => (1 : Nat)) (r+1) t := by
  constructor
  · intro w n hn
    have zero : ∀ h ∈ firstHits mark t, contribution w n h = 0 := by
      intro h hh
      rw [contribution_eq]
      split
      · next lt => exact sphere_leaf w h.2 (earlier h hh (by omega)) (by omega)
      · rfl
    have sumZero : ((firstHits mark t).map (contribution w n)).sum = 0 := by
      have eqn := List.map_congr_left zero
      rw [eqn]
      simp
    simpa [sumZero] using sphere_prune_add_first_hits mark w t n
  · obtain ⟨h, hh, depth, nonempty⟩ := live
    let w := fun _ : A => (1 : Nat)
    have pos : 0 < contribution w (r+1) h := by
      rw [contribution_eq, depth, if_pos (by omega), show r+1-r=1 by omega]
      exact sphere_one_pos h.2 nonempty
    have larger : 0 < ((firstHits mark t).map (contribution w (r+1))).sum := by
      have member := List.mem_map_of_mem (f := contribution w (r+1)) hh
      exact pos.trans_le (List.single_le_sum (by simp) _ member)
    have count := sphere_prune_add_first_hits mark w t (r+1)
    change sphere w (r+1) (prune mark t) < sphere w (r+1) t
    omega

assert_kernel_only TetraStereo.Combinatorics.FirstReturnPruning.mem_firstHits_iff
assert_kernel_only TetraStereo.Combinatorics.FirstReturnPruning.firstHits_sound
assert_kernel_only TetraStereo.Combinatorics.FirstReturnPruning.firstHits_prefix_free
assert_kernel_only TetraStereo.Combinatorics.FirstReturnPruning.contribution_eq
assert_kernel_only TetraStereo.Combinatorics.FirstReturnPruning.sphere_prune_add_first_hits
assert_kernel_only TetraStereo.Combinatorics.FirstReturnPruning.first_affected_sphere

end TetraStereo.Combinatorics.FirstReturnPruning
