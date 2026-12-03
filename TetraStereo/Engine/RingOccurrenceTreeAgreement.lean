import TetraStereo.Engine.RingAlkeneAuxiliary

/-! The observer-parameterized branch-key compiler sorts siblings, while the
direct occurrence builder preserves input bond order. Both retain complete
source nodes. An algebra taking a multiset of *recursively evaluated
subtrees* observes branching and multiplicity independently of that order. -/
namespace TetraStereo.Engine.RingOccurrenceTreeAgreement
open OneCenter RawMolecule

mutual
  def evaluate {α : Type} (node : CanonicalBranchNode → Multiset α → α) : CanonicalSourceTree → α
    | .node n ts => node n (evaluateForest node ts : List α)
  def evaluateForest {α : Type} (node : CanonicalBranchNode → Multiset α → α) : CanonicalSourceForest → List α
    | .nil => []
    | .cons t ts => evaluate node t :: evaluateForest node ts
end

private theorem evaluate_ofList {α : Type} (node : CanonicalBranchNode → Multiset α → α)
    (ts : List CanonicalSourceTree) :
    evaluateForest node (.ofList ts) = ts.map (evaluate node) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (_ :: ·) ih

private def model {α : Type} (m : RawMolecule) (node : CanonicalBranchNode → Multiset α → α) :
    Nat → CanonicalBranchNode → α
  | 0,n => node n 0
  | d+1,n => node n ((m.canonicalChildren n).map (model m node d) : List α)

private theorem terminal_children {m : RawMolecule} {n : CanonicalBranchNode} (h : m.canonicalTerminal n) :
    m.canonicalChildren n = [] := by
  unfold canonicalTerminal at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · simp [canonicalChildren,h]
  · simpa using h

private theorem collect (ks : List CanonicalBranchKey) (ok : ∀ x ∈ ks, x.sourceTree?.isSome) :
    canonicalSourceForest? ks = some (.ofList (ks.filterMap (·.sourceTree?))) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (ok k (by simp))
    simp [canonicalSourceForest?,ht,ih (fun k hk => ok k (by simp [hk])),CanonicalSourceForest.ofList]

private theorem read_children {α : Type} (f : CanonicalBranchNode → Option CanonicalBranchKey)
    (observe : CanonicalSourceTree → α) (g : CanonicalBranchNode → α)
    (step : ∀ x k, f x = some k → ∃ t, k.sourceTree? = some t ∧ observe t = g x)
    (xs : List CanonicalBranchNode) (ks : List CanonicalBranchKey) (h : xs.mapM f = some ks) :
    (∀ k ∈ ks, k.sourceTree?.isSome) ∧
      (ks.filterMap (·.sourceTree?)).map observe = xs.map g := by
  induction xs generalizing ks with
  | nil => simp at h; subst ks; simp
  | cons x xs ih =>
    cases hf : f x with
    | none => simp [List.mapM_cons,hf] at h
    | some key =>
      cases hs : xs.mapM f with
      | none => simp [List.mapM_cons,hf,hs] at h
      | some keys =>
        simp [List.mapM_cons,hf,hs] at h
        subst ks
        obtain ⟨t,ht,eq⟩ := step x key hf
        obtain ⟨ok,tail⟩ := ih keys hs
        simpa [ht,eq,tail] using ok

private theorem root_tree (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat)
    (n : CanonicalBranchNode) (complete : Bool) (key : CanonicalBranchKey)
    (h : m.canonicalRootKeyAuthoritativeWithRule1b? obs n complete = some key) :
    key.sourceTree? = some (.node n .nil) := by
  unfold canonicalRootKeyAuthoritativeWithRule1b? at h
  cases x : m.canonicalRule1aLabelAuthoritative? n <;> cases y : obs n <;> simp [x,y] at h
  subst key; rfl

private theorem compiled {α : Type} (m : RawMolecule) (node : CanonicalBranchNode → Multiset α → α)
    (obs : CanonicalBranchNode → Option Nat) (d : Nat) (n : CanonicalBranchNode) (key : CanonicalBranchKey)
    (h : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs d n = some key) :
    ∃ t, key.sourceTree? = some t ∧ evaluate node t = model m node d n := by
  induction d generalizing n key with
  | zero => exact ⟨_,root_tree _ _ _ _ _ h,rfl⟩
  | succ d ih =>
    unfold buildCanonicalBranchKeyAuthoritativeWithRule1b at h
    by_cases term : m.canonicalTerminal n
    · simp only [term,if_true] at h
      exact ⟨_,root_tree _ _ _ _ _ h,by simp [model,terminal_children term,evaluate,evaluateForest]⟩
    · simp only [term] at h
      split at h
      · contradiction
      rename_i width
      cases cs : (m.canonicalChildren n).mapM (m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs d) with
      | none => simp [cs] at h
      | some keys =>
        cases sorted : sortCanonicalKeys? keys with
        | none => simp [cs,sorted] at h
        | some ks =>
          cases root : m.canonicalRootKeyAuthoritativeWithRule1b? obs n (ks.all fun k => k.complete) with
          | none => simp [cs,sorted,root] at h
          | some rk =>
            simp [cs,sorted,root] at h
            obtain ⟨_,rfl⟩ := h
            obtain ⟨ok,eq⟩ := read_children _ _ _ ih _ _ cs
            have perm := sortCanonicalKeys?_perm _ _ sorted
            have forest := collect ks (fun k hk => ok k (perm.mem_iff.mp hk))
            refine ⟨.node n (.ofList (ks.filterMap (·.sourceTree?))),?_,?_⟩
            · simp [assembleCanonicalBranchKey,root_tree _ _ _ _ _ root,forest]
            · simp only [evaluate,evaluate_ofList,model]
              apply congrArg (node n)
              rw [← eq]
              exact Quot.sound ((perm.filterMap _).map _)

private theorem direct {α : Type} (m : RawMolecule) (node : CanonicalBranchNode → Multiset α → α)
    (d : Nat) (n : CanonicalBranchNode) (t : CanonicalSourceTree)
    (h : RingCoreCopies.occurrenceTree? m d n = some t) : evaluate node t = model m node d n := by
  induction d generalizing n t with
  | zero =>
    simp only [RingCoreCopies.occurrenceTree?] at h
    split at h
    · obtain rfl := Option.some.inj h; rfl
    · contradiction
  | succ d ih =>
    simp only [RingCoreCopies.occurrenceTree?] at h
    cases hc : (m.canonicalChildren n).mapM (RingCoreCopies.occurrenceTree? m d) with
    | none => simp [hc] at h
    | some cs =>
      simp [hc] at h
      subst t
      simp only [evaluate,evaluate_ofList,model]
      apply congrArg (node n)
      suffices cs.map (evaluate node) = (m.canonicalChildren n).map (model m node d) by rw [this]
      generalize m.canonicalChildren n = xs at hc ⊢
      induction xs generalizing cs with
      | nil => simp at hc; subst cs; rfl
      | cons x xs tail =>
        cases h1 : RingCoreCopies.occurrenceTree? m d x <;> cases h2 : xs.mapM (RingCoreCopies.occurrenceTree? m d) <;>
          simp [List.mapM_cons,h1,h2] at hc
        subst cs; simp [ih _ _ h1,tail _ h2]

/-- For any observer, physical molecule and construction fuel, every
successful authoritative source tree and direct raw tree agree under every
sibling-permutation-invariant recursive interpretation of complete nodes. -/
theorem source_tree_agreement (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat)
    (d : Nat) (n : CanonicalBranchNode) (key : CanonicalBranchKey) (t : CanonicalSourceTree)
    (built : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs d n = some key)
    (read : RingCoreCopies.occurrenceTree? m d n = some t) :
    ∃ source, key.sourceTree? = some source ∧ ∀ {α : Type} (node : CanonicalBranchNode → Multiset α → α),
      evaluate node source = evaluate node t := by
  obtain ⟨s,hs,_⟩ := compiled m (fun _ _ => ()) obs d n key built
  refine ⟨s,hs,?_⟩
  intro α node
  obtain ⟨s',hs',eq⟩ := compiled m node obs d n key built
  rw [hs] at hs'
  exact (Option.some.inj hs' ▸ eq).trans (direct m node d n t read).symm

end TetraStereo.Engine.RingOccurrenceTreeAgreement
assert_kernel_only TetraStereo.Engine.RingOccurrenceTreeAgreement.source_tree_agreement
