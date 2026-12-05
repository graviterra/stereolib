import TetraStereo.Engine.RingEndocyclicClosure
import TetraStereo.OneCenter.RawLocalizedActualConstructedKeyTransport

/-! When pre-visiting the far endpoint removes observable Rule 1a entries. -/
namespace PartnerExposure
open TetraStereo.OneCenter TetraStereo.Engine RingEndocyclicCoreCut RawMolecule
open RawLocalizedActualConstructedKeyTransport

def entries : Tree → Nat
  | .node _ cs => 1 + (cs.map entries).sum

private theorem positive (t : Tree) : 0 < entries t := by
  cases t
  simp [entries]

private theorem sum_comparison {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum ∧
    ((xs.map f).sum = (xs.map g).sum ↔ ∀ x ∈ xs, f x = g x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨bound,equiv⟩ := ih (fun y hy => le y (by simp [hy]))
    have hx := le x (by simp)
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← equiv]
    omega

/-- A first return changes the size of the atom-labelled tree exactly when
some descendants of a real opposite endpoint are visible within the depth. -/
theorem cut_count (m : RawMolecule) (q fuel : Nat) (n : CanonicalBranchNode) :
    let short := entries (tree m (· == q) fuel n)
    let full := entries (tree m (fun _ => false) fuel n)
    short ≤ full ∧ (short = full ↔ exposesPartner m q fuel n = false) := by
  induction fuel generalizing n with
  | zero => simp [tree,exposesPartner]
  | succ fuel ih =>
    cases leaf : n.forcedLeaf with
    | true => simp [tree,exposesPartner,leaf]
    | false =>
      by_cases hit : n.atom = q
      · cases kids : m.canonicalChildren n with
        | nil => simp [tree,exposesPartner,leaf,hit,kids,entries]
        | cons child rest =>
          have pos := positive (tree m (fun _ => false) fuel child)
          simp [tree,exposesPartner,leaf,hit,kids,entries,List.map_map]
          omega
      · have h := sum_comparison (m.canonicalChildren n)
          (fun c => entries (tree m (· == q) fuel c))
          (fun c => entries (tree m (fun _ => false) fuel c)) (fun c _ => (ih c).1)
        simpa [tree,entries,exposesPartner,leaf,hit,List.map_map,Function.comp_def,
          List.any_eq_false,← (ih _).2] using h

private theorem root_count {m : RawMolecule} {obs : CanonicalBranchNode → Option Nat}
    {n : CanonicalBranchNode} {b : Bool} {k : CanonicalBranchKey}
    (ok : m.canonicalRootKeyAuthoritativeWithRule1b? obs n b = some k) : k.nodeCount = 1 := by
  cases a : m.canonicalRule1aLabelAuthoritative? n <;> cases d : obs n <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,a,d] at ok
  subst k
  rfl

private theorem child_counts {α : Type} {f : α → Option CanonicalBranchKey} {g : α → Nat}
    (eqv : ∀ x k, f x = some k → k.nodeCount = g x) (xs : List α) (ks : List CanonicalBranchKey)
    (ok : xs.mapM f = some ks) : (ks.map CanonicalBranchKey.nodeCount).sum = (xs.map g).sum := by
  induction xs generalizing ks with
  | nil => simp at ok; subst ks; rfl
  | cons x xs ih =>
    cases a : f x <;> cases b : xs.mapM f <;> simp [List.mapM_cons,a,b] at ok
    subst ks
    simp [eqv _ _ a,ih _ b]

/-- Each occurrence contributes one actual Rule 1a entry after production sorting. -/
theorem key_count (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat)
    (fuel : Nat) (n : CanonicalBranchNode) (k : CanonicalBranchKey)
    (ok : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel n = some k) :
    k.nodeCount = entries (tree m (fun _ => false) fuel n) := by
  induction fuel generalizing n k with
  | zero => simpa [tree,entries] using root_count ok
  | succ fuel ih =>
    unfold buildCanonicalBranchKeyAuthoritativeWithRule1b at ok
    split at ok
    · rw [root_count ok]
      rename_i term
      cases leaf : n.forcedLeaf with
      | true => simp [tree,leaf,entries]
      | false =>
        have empty : m.canonicalChildren n = [] := by simpa [canonicalTerminal,leaf] using term
        simp [tree,leaf,empty,entries]
    · rename_i term
      have leaf : n.forcedLeaf = false := by
        cases h : n.forcedLeaf <;> simp_all [canonicalTerminal]
      dsimp only at ok
      split at ok
      · contradiction
      · cases c : (m.canonicalChildren n).mapM (m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel) <;>
          simp [c] at ok
        rename_i ks
        cases s : sortCanonicalKeys? ks <;> simp [s] at ok
        rename_i sorted
        cases r : m.canonicalRootKeyAuthoritativeWithRule1b? obs n (sorted.all (·.complete)) <;>
          simp [r] at ok
        subst k
        rw [assembleCanonicalBranchKey_nodeCount,root_count r,
          sum_nodeCount_eq_of_perm (sortCanonicalKeys?_perm _ _ s),child_counts ih _ _ c]
        simp [tree,entries,leaf,List.map_map,Function.comp_def]

/-- A partner return is observable exactly when the fresh production table has
strictly more atomic entries than the partner-entered table. -/
theorem entries_lost_iff (m : RawMolecule) (ordinary : OrdinaryOrders m) (p q a fuel : Nat)
    (outside : a ≠ q) (obs : CanonicalBranchNode → Option Nat) (fresh entered : CanonicalBranchKey)
    (hf : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel (canonicalRoot p a) = some fresh)
    (he : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel ⟨a,p,[a,p,q],.realAtom⟩ = some entered) :
    entered.nodeCount < fresh.nodeCount ↔ exposesPartner m q fuel (canonicalRoot p a) = true := by
  rw [key_count _ _ _ _ _ hf,key_count _ _ _ _ _ he,exterior_cut m ordinary p q a fuel outside]
  have ⟨le,eqv⟩ := cut_count m q fuel (canonicalRoot p a)
  cases h : exposesPartner m q fuel (canonicalRoot p a) <;> simp [h] at eqv ⊢ <;> omega

private theorem lex_weight {α : Type} (cmp : α → α → Ordering) (weight : α → Nat)
    (same : ∀ x y, cmp x y = .eq → weight x = weight y) (xs ys : List α)
    (h : xs.compareLex cmp ys = .eq) : (xs.map weight).sum = (ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.compareLex] at h
    | cons y ys =>
      cases e : cmp x y <;> simp [List.compareLex,e] at h
      exact congrArg₂ (· + ·) (same _ _ e) (ih _ h)

/-- The numerical Rule 1a comparator itself distinguishes the two readings
of this *same arm* when a return exposes a child. Its order relative to a
different competing ligand is a separate comparison. -/
theorem exposed_arm_distinguished (m : RawMolecule) (ordinary : OrdinaryOrders m)
    (p q a fuel : Nat) (outside : a ≠ q) (obs : CanonicalBranchNode → Option Nat)
    (fresh entered : CanonicalBranchKey)
    (hf : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel (canonicalRoot p a) = some fresh)
    (he : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel ⟨a,p,[a,p,q],.realAtom⟩ = some entered)
    (exposed : exposesPartner m q fuel (canonicalRoot p a) = true) :
    RingEndocyclicClosure.rule1a fresh entered ≠ .eq := by
  intro tie
  have less := (entries_lost_iff m ordinary p q a fuel outside obs fresh entered hf he).2 exposed
  rw [nodeCount_eq_sum,nodeCount_eq_sum] at less
  apply (Nat.ne_of_gt less)
  apply lex_weight _ _ _ _ _ tie
  intro v w eqv
  have lengths := lex_weight _ (fun _ => 1) (fun _ _ _ => rfl) v w eqv
  simpa using lengths

end PartnerExposure

assert_kernel_only PartnerExposure.entries_lost_iff
assert_kernel_only PartnerExposure.exposed_arm_distinguished
#print axioms PartnerExposure.exposed_arm_distinguished
