import TetraStereo.Engine.RingTransitivePolicy

/-! Identifiability of mixed real/copy comparisons from equal-sphere ties. -/
namespace TetraStereo.Engine.RingMixedCalibration
open RingMixedPrecedence RingMixedPolicySearch RingTransitivePolicy
open private assignment assignment_trans assigned_fits boundary positions_trans from TetraStereo.Engine.RingTransitivePolicy

abbrev Record := Question × Ordering

/-- All entries, including repeated observations, must hold simultaneously. -/
def Realizes (p : Policy) (xs : List Record) := ∀ e ∈ xs, p e.1.1 e.1.2 = e.2

theorem records_iff (xs : List Record) :
    (∃ p, Std.TransCmp (slot p) ∧ Realizes p xs) ↔
    ∀ e ∈ xs, ∀ f ∈ xs, Compatible e f := by
  constructor
  · rintro ⟨p,inst,ok⟩ e he f hf
    unfold Compatible
    rw [← ok e he,← ok f hf]
    exact boundary p
  · intro clear
    exact ⟨assignment xs,assignment_trans xs,fun e he => assigned_fits xs clear _ _ _ he⟩

private def tie (k : Nat) : Record := ((k,k),.eq)

private theorem against_tie (d s k : Nat) (o : Ordering) :
    (Compatible ((d,s),o) (tie k) ∧ Compatible (tie k) ((d,s),o)) ↔
      (min d s ≤ k ∧ k ≤ max d s → o = compare s d) := by
  rcases lt_trichotomy s d with lt | rfl | gt
  · rw [Nat.compare_eq_lt.mpr lt]
    cases o <;> simp [Compatible,tie] <;> omega
  · rw [Nat.compare_eq_eq.mpr (rfl : s = s)]
    cases o <;> simp [Compatible,tie] <;> omega
  · rw [Nat.compare_eq_gt.mpr gt]
    cases o <;> simp [Compatible,tie] <;> omega

/-- A measured diagonal equality forces the numerical comparison exactly
when its depth lies between the two queried depths, endpoints included.
Outside all such intervals each of the three answers has a global witness. -/
theorem anchors_exact (ks : List Nat) (d s : Nat) (o : Ordering) :
    (∃ p, Std.TransCmp (slot p) ∧ (∀ k ∈ ks, p k k = .eq) ∧ p d s = o) ↔
      ((∃ k ∈ ks, min d s ≤ k ∧ k ≤ max d s) → o = compare s d) := by
  let q : Record := ((d,s),o)
  let xs := q :: ks.map tie
  have data (p : Policy) : Realizes p xs ↔ (∀ k ∈ ks, p k k = .eq) ∧ p d s = o := by
    simp [Realizes,xs,q,tie,and_comm]
  constructor
  · rintro ⟨p,inst,known⟩ ⟨k,hk,interval⟩
    have clear := (records_iff xs).mp ⟨p,inst,(data p).mpr known⟩
    have mem : tie k ∈ xs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
    exact (against_tie d s k o).mp ⟨clear _ List.mem_cons_self _ mem,clear _ mem _ List.mem_cons_self⟩ interval
  · intro forced
    have each (k) (hk : k ∈ ks) := (against_tie d s k o).mpr (fun hit => forced ⟨k,hk,hit⟩)
    have clear : ∀ e ∈ xs, ∀ f ∈ xs, Compatible e f := by
      intro e he f hf
      simp only [xs,List.mem_cons,List.mem_map] at he hf
      rcases he with rfl | ⟨a,ha,rfl⟩ <;> rcases hf with rfl | ⟨b,hb,rfl⟩
      · cases o <;> simp [Compatible,q]
      · exact (each b hb).1
      · exact (each a ha).2
      · simp [Compatible,tie]; omega
    obtain ⟨p,inst,h⟩ := (records_iff xs).mpr clear
    exact ⟨p,inst,(data p).mp h⟩

/-- Equality of real and duplicate nodes at every common depth uniquely
identifies the numerical mixed policy among transitive comparisons. -/
theorem diagonal_unique (p : Policy) [Std.TransCmp (slot p)] :
    (∀ k, p k k = .eq) ↔ p = numeric := by
  constructor
  · intro h
    funext d s
    apply (anchors_exact [d] d s (p d s)).mp ⟨p,inferInstance,fun k _ => h k,rfl⟩
    exact ⟨d,by simp,min_le_left ..,le_max_left ..⟩
  · rintro rfl k
    simp [numeric,OneCenter.RawMolecule.compareRule1bRootDistance,flip]

/-- Keep every unequal-depth comparison numerical while independently
choosing the outcome at each equal depth. -/
def atEqualDepth (choice : Nat → Ordering) : Policy :=
  fun d s => if d = s then choice d else numeric d s

private def offset : Ordering → Nat
  | .gt => 0
  | .eq => 1
  | .lt => 2

theorem equal_depths_independent (choice : Nat → Ordering) :
    Std.TransCmp (slot (atEqualDepth choice)) := by
  let copy := fun d => 3*d + offset (choice d)
  let real := fun s => 3*s + 1
  have bound (d) : offset (choice d) ≤ 2 := by cases choice d <;> decide
  have hc : StrictMono copy := by
    intro i j lt
    dsimp [copy]; have h := bound i; omega
  have hr : StrictMono real := by
    intro i j lt
    dsimp [real]; omega
  have rep : atEqualDepth choice = fun d s => compare (real s) (copy d) := by
    funext d s
    unfold atEqualDepth numeric OneCenter.RawMolecule.compareRule1bRootDistance
    dsimp [copy,real,flip]
    rcases lt_trichotomy d s with lt | rfl | gt
    · have h := bound d
      rw [if_neg lt.ne,Nat.compare_eq_gt.mpr lt,Nat.compare_eq_gt.mpr (by omega)]
    · rw [if_pos rfl]
      cases choice d <;> simp [offset,Nat.compare_eq_ite_lt]
    · rw [if_neg gt.ne',Nat.compare_eq_lt.mpr gt,Nat.compare_eq_lt.mpr (by omega)]
  rw [rep]
  exact positions_trans hc hr

/-- Even observing every other mixed comparison cannot determine the
answer at one unmeasured equal depth. -/
theorem one_missing (k : Nat) (o : Ordering) :
    ∃ p, Std.TransCmp (slot p) ∧ p k k = o ∧
      ∀ d s, (d,s) ≠ (k,k) → p d s = numeric d s := by
  let choice := fun d => if d = k then o else Ordering.eq
  refine ⟨atEqualDepth choice,equal_depths_independent _,by simp [atEqualDepth,choice],?_⟩
  intro d s h
  by_cases eqn : d = s
  · subst s
    have ne : d ≠ k := by rintro rfl; exact h rfl
    simp [atEqualDepth,choice,ne,numeric,OneCenter.RawMolecule.compareRule1bRootDistance,flip]
  · simp [atEqualDepth,eqn]

open OneCenter RawMolecule

/-- For an outward ring return whose represented occurrence is at or
before the focus, compare its closure length to twice the comparison sphere.
The real atom is compared at the same sphere s. -/
theorem return_midpoint {view} {n origin r : CanonicalBranchNode} {d} {f : List Nat} (start : f ≠ [])
    (outward : f <+: n.history.reverse) (tag : n.provenance = .ringDuplicate d)
    (found : RingAuxiliaryClosureChoice.origin? view n d = some origin)
    (before : origin.depth ≤ f.length-1) (real : r.provenance = .realAtom)
    (s : Nat) (sphere : n.depth = (f.length-1)+s) :
    (do let x ← RingAuxiliaryClosureChoice.distance? .auxiliary view f.reverse s n
        let y ← RingAuxiliaryClosureChoice.distance? .auxiliary view f.reverse s r
        return numeric x y) = some (compare (2*s) (n.depth-origin.depth)) := by
  rw [RingOutwardOriginDepth.observation start outward]
  simp only [RingOutwardOriginDepth.folded?,CanonicalBranchNode.forcedLeaf,tag,
    RingAuxiliaryClosureChoice.distance?,found,real]
  apply congrArg some
  change compare s (RingOutwardOriginDepth.gap (f.length-1) origin.depth) = _
  simp only [RingOutwardOriginDepth.gap,Nat.compare_eq_ite_lt]
  split_ifs <;> first | rfl | omega

end TetraStereo.Engine.RingMixedCalibration
assert_kernel_only TetraStereo.Engine.RingMixedCalibration.anchors_exact
assert_kernel_only TetraStereo.Engine.RingMixedCalibration.diagonal_unique
assert_kernel_only TetraStereo.Engine.RingMixedCalibration.one_missing
assert_kernel_only TetraStereo.Engine.RingMixedCalibration.return_midpoint
