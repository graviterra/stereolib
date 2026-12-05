import TetraStereo.Engine.RingAlkeneValence

set_option maxHeartbeats 50000
namespace TetraStereo.Engine.RingAlkeneValencePolicy
open OneCenter RawMolecule RingAlkeneRefinement RingAlkeneValence
open private Marked recover_marks same_numbers from TetraStereo.Engine.RingValenceRankTotal
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private marked from TetraStereo.Engine.RingAlkeneValence
open private first from TetraStereo.Engine.RingAlkeneRefinement
open RingAlkeneUniformOrder RingMixedPrecedence
open private same_policy attached_tags from TetraStereo.Engine.RingMixedPrecedence

private theorem order_same {m many a b} (l : Marked m many a) (r : Marked m many b)
    (p q : Policy) (fallback : Later) :
    order (completion p fallback) a b = order (completion q fallback) a b := by
  suffices RingMixedLigandOrder.byPolicy? p a b = RingMixedLigandOrder.byPolicy? q a b by
    simp [order,completion,this]
  unfold RingMixedLigandOrder.byPolicy?
  dsimp only
  split
  · rfl
  · rename_i tied
    have tie : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a = .eq := by simpa using tied
    have flags : duplicateSlots a = duplicateSlots b := by
      rw [recover_marks l,recover_marks r,same_numbers l r tie]
    cases ok : a.complete && b.complete with
    | false => simp [guard]
    | true =>
      cases hx : attach? a with
      | none => simp [guard]
      | some x =>
        cases hy : attach? b with
        | none => simp [guard]
        | some y =>
          have same := (attached_tags hx).trans (flags.trans (attached_tags hy).symm)
          simp [guard,ordering,same_policy p q x y same]

private theorem insert_same {α : Type} (P : α → Prop) (f g : α → α → Prop)
    [DecidableRel f] [DecidableRel g] (agree : ∀ a b, P a → P b → (f a b ↔ g a b))
    {a} (ha : P a) (xs : List α) (good : ∀ x ∈ xs, P x) :
    xs.orderedInsert f a = xs.orderedInsert g a := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.orderedInsert_cons,agree a b ha (good b (by simp)),
      ih (fun x hx => good x (by simp [hx]))]

private theorem sorted_same {α : Type} (P : α → Prop) (f g : α → α → Prop)
    [DecidableRel f] [DecidableRel g] (agree : ∀ a b, P a → P b → (f a b ↔ g a b))
    (xs : List α) (good : ∀ x ∈ xs, P x) : xs.insertionSort f = xs.insertionSort g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.insertionSort_cons,ih (fun x h => good x (by simp [h]))]
    exact insert_same P f g agree (good a (by simp)) _ (fun x h =>
      good x (List.mem_cons_of_mem a ((List.perm_insertionSort ..).mem_iff.mp h)))

/-- No mixed real/copy choice changes any recursively sorted full key.
Duplicate/duplicate distance comparisons and real isotope masses still act. -/
theorem build_policy_independent {m many} (dom : Domain m many) (p q : Policy)
    (fallback : Later) (obs : CanonicalBranchNode → Option Nat) (fuel : Nat) {n}
    (atNode : Reached m n) :
    build (completion p fallback) m obs fuel n = build (completion q fallback) m obs fuel n := by
  induction fuel generalizing n with
  | zero => simp only [build]
  | succ k ih =>
    have kids : (m.canonicalChildren n).mapM (build (completion p fallback) m obs k) =
        (m.canonicalChildren n).mapM (build (completion q fallback) m obs k) :=
      RingFrameTransport.mapM_congr_mem _ _ _ (fun u member => ih (.child atNode member))
    cases root : m.canonicalRootKeyAuthoritativeWithRule1b? obs n true with
    | none => simp [build,root]
    | some base =>
      cases term : m.canonicalTerminal n with
      | true => simp [build,root,term]
      | false =>
        by_cases fits : (m.canonicalChildren n).length ≤ authoritativeChildSlots
        · cases res : (m.canonicalChildren n).mapM (build (completion q fallback) m obs k) with
          | none => simp [build,root,term,fits,guard,kids,res]
          | some ks =>
            have good (x) (hx : x ∈ ks) : Marked m many x := by
              obtain ⟨u,member,ok⟩ := RingRetainedUnitPass.forOutput res hx
              exact marked dom _ _ _ (.child atNode member) ok
            have agree (a b : CanonicalBranchKey) (ha : Marked m many a) (hb : Marked m many b) :
                first (completion p fallback) a b ↔ first (completion q fallback) a b := by
              unfold first
              rw [order_same ha hb p q fallback]
            have same := sorted_same (Marked m many) _ _ agree ks good
            simp [build,root,term,fits,guard,kids,res,same]
        · simp [build,root,term,fits,guard]

private theorem occurrence_reached {m : RawMolecule} {ids n}
    (hit : RingChemicalPriority.occurrence? m ids = some n) : Reached m n := by
  cases ids with
  | nil => contradiction
  | cons a path =>
    unfold RingChemicalPriority.occurrence? at hit
    by_cases valid : a < m.atomCount
    · simp [guard,valid] at hit
      suffices ∀ (walk : List Nat) (start : CanonicalBranchNode), Reached m start →
          walk.foldlM (m := Option) (fun u i => (m.canonicalChildren u).find? fun v =>
            v.atom == i && !v.forcedLeaf) start = some n → Reached m n from
        this path _ (.root ⟨a,valid⟩) hit
      intro walk
      induction walk with
      | nil => intro start old eq; cases eq; exact old
      | cons i rest ih =>
        intro start old eq
        cases e : (m.canonicalChildren start).find? (fun v => v.atom == i && !v.forcedLeaf) with
        | none => simp [List.foldlM,e] at eq
        | some u => exact ih u (.child old (List.mem_of_find?_eq_some e)) (by simpa [List.foldlM,e] using eq)
    · simp [guard,valid] at hit

open Rule1bRepresentedProfileFidelity (representedRule1bObservation)

private theorem arm_independent {m many} (dom : Domain m many) (p q fallback hist i) :
    arm (completion p fallback) m hist i = arm (completion q fallback) m hist i := by
  unfold arm
  cases found : RingChemicalPriority.occurrence? m (hist ++ [i]) with
  | none => simp
  | some n =>
    exact build_policy_independent dom p q fallback representedRule1bObservation (m.atomCount+1)
      (occurrence_reached found)

private theorem arm_marked {m many} (dom : Domain m many) {late hist i k}
    (ok : arm late m hist i = some k) : Marked m many k := by
  unfold arm at ok
  obtain ⟨n,found,h⟩ := Option.bind_eq_some_iff.mp ok
  exact marked dom late representedRule1bObservation (m.atomCount+1) (occurrence_reached found) h

theorem pair_policy_independent {m many} (dom : Domain m many) (p q : Policy) (fallback : Later) :
    pair (completion p fallback) m = pair (completion q fallback) m := by
  funext hist a b
  simp only [pair,arm_independent dom p q fallback]
  cases l : arm (completion q fallback) m hist a with
  | none => simp
  | some x =>
    cases r : arm (completion q fallback) m hist b with
    | none => simp
    | some y =>
      exact congrArg some (order_same (arm_marked dom l) (arm_marked dom r) p q fallback)

open private native from TetraStereo.Engine.RingMixedPrecedence

/-- A numerical mixed policy with the native fallback is just the native
complete-key comparator. No mixed table needs to be built to execute it. -/
theorem native_completion : completion numeric compareCanonicalBranchKeys = compareCanonicalBranchKeys := by
  funext a b
  unfold completion RingMixedLigandOrder.byPolicy?
  dsimp only
  cases h : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a with
  | lt | gt => simp [h,compareCanonicalBranchKeys,compareLex,Ordering.byKey]
  | eq =>
    cases ok : a.complete && b.complete <;> simp [guard]
    cases hx : attach? a with
    | none => rfl
    | some x =>
      cases hy : attach? b with
      | none => rfl
      | some y => exact native hx hy

/-- Geometric E/Z under independent endpoint roots. The checked graph
domain certifies the choice of mixed precedence for every ligand comparison. -/
def fromEnds? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) (many : Nat → Bool := carbonOrOxygen) :
    Option AlkeneEZ := do
  guard (accepts m many)
  let f ← frame m g i j
  bond (pair compareCanonicalBranchKeys m) f false false

theorem fromEnds_eq {m many} (ok : accepts m many = true) (g i j) (p : Policy) :
    fromEnds? m g i j many = (frame m g i j).bind (fun f =>
      bond (pair (completion p compareCanonicalBranchKeys) m) f false false) := by
  have same := pair_policy_independent (accepts_domain ok) numeric p compareCanonicalBranchKeys
  rw [native_completion] at same
  simp [fromEnds?,ok,guard,same]

theorem fromEnds_nonmancude {m} (ok : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (empty : m.localizedMancudeEdges = []) (g i j) (p : Policy) :
    fromEnds? m g i j = (frame m g i j).bind (fun f =>
      bond (pair (completion p compareCanonicalBranchKeys) m) f false false) :=
  fromEnds_eq (domain_accepts (nonmancude_domain ok empty)) g i j p

theorem fromEnds_comm (m g i j many) : fromEnds? m g i j many = fromEnds? m g j i many := by
  simp only [fromEnds?,frame,min_comm i j,max_comm i j]

end TetraStereo.Engine.RingAlkeneValencePolicy
assert_kernel_only TetraStereo.Engine.RingAlkeneValencePolicy.build_policy_independent
assert_kernel_only TetraStereo.Engine.RingAlkeneValencePolicy.pair_policy_independent
assert_kernel_only TetraStereo.Engine.RingAlkeneValencePolicy.fromEnds_eq
assert_kernel_only TetraStereo.Engine.RingAlkeneValencePolicy.fromEnds_comm
assert_kernel_only TetraStereo.Engine.RingAlkeneValencePolicy.fromEnds_nonmancude
