import TetraStereo.Engine.RingMonoalkeneReport

/-! Exact Rule 1a chain-profile bounds for acyclic completions of ring alkenes. -/
namespace TetraStereo.Engine.RingAlkeneReturnCaps
open RingMonoalkeneReport.Exocyclic (chainProfile)

/-- Beyond a common chain, replacing the missing axis by an alkyl of c carbons
makes the comparison exactly one of chain lengths. The row counts exclude the
last carbon, whose row is [H,H,H]. -/
theorem saturated_rank (k c t : Nat) :
    compare (chainProfile (k+c) [1,1,1]) (chainProfile t [1,1,1]) = compare (k+c) t := by
  generalize k+c = n
  induction n generalizing t with
  | zero => cases t <;> rfl
  | succ n ih => cases t with
    | zero => rfl
    | succ t =>
      change compare (chainProfile n [1,1,1]) (chainProfile t [1,1,1]) = _
      rw [ih]
      simp [compare,compareOfLessAndEq]

/-- Two carbon entries in the deciding row beat any straight chain,
regardless of the third entry or any later branching. -/
theorem two_carbon_rank (k t z : Nat) (later : List (List Nat)) :
    compare (chainProfile k [6,6,z] ++ later) (chainProfile t [1,1,1]) = .gt := by
  induction k generalizing t with
  | zero => cases t <;> rfl
  | succ k ih => cases t with
    | zero => rfl
    | succ t => exact ih t

theorem methylene_rank (k t : Nat) (later : List (List Nat)) :
    compare (chainProfile k [6,6,1] ++ later) (chainProfile t [1,1,1]) = .gt :=
  two_carbon_rank k t 1 later

/-- Possible strict or tied outcomes when the return has a saturated alkyl
completion of any length (zero denotes H capping) or an exomethylene cap. -/
def Reachable (k t : Nat) (o : Ordering) : Prop :=
  (∃ c, compare (chainProfile (k+c) [1,1,1]) (chainProfile t [1,1,1]) = o) ∨
  (∃ later, compare (chainProfile k [6,6,1] ++ later) (chainProfile t [1,1,1]) = o)

/-- The full set of attainable arm priorities for arbitrary finite chains.
Greater is always attainable; equality and loss have different thresholds. -/
theorem attainable_orders (k t : Nat) (o : Ordering) :
    Reachable k t o ↔ match o with | .gt => True | .eq => k ≤ t | .lt => k < t := by
  cases o with
  | gt =>
    exact ⟨fun _ => trivial, fun _ => Or.inr ⟨[],methylene_rank k t []⟩⟩
  | eq =>
    simp only [Reachable,saturated_rank,methylene_rank,compare_eq_iff_eq,reduceCtorEq,
      exists_const,or_false]
    constructor
    · rintro ⟨c,h⟩; omega
    · intro h; exact ⟨t-k,by omega⟩
  | lt =>
    simp only [Reachable,saturated_rank,methylene_rank,compare_lt_iff_lt,reduceCtorEq,
      exists_const,or_false]
    constructor
    · rintro ⟨c,h⟩; omega
    · intro h; exact ⟨0,by omega⟩

/-- At a far endpoint with an intact straight carbon pendant of length m,
capping with H gives a single continuous chain. Any additional carbon
entry gives at least two C entries there, whatever follows that row. -/
def WithPendant (k m : Nat) (rows : List (List Nat)) : Prop :=
  rows = chainProfile (k+m) [1,1,1] ∨
  ∃ z tail, rows = chainProfile k [6,6,z] ++ tail

def rankAgainst (rows : List (List Nat)) (t : Nat) :=
  compare rows (chainProfile t [1,1,1])

theorem pendant_outcomes (k m t : Nat) (o : Ordering) :
    (∃ rows, WithPendant k m rows ∧ rankAgainst rows t = o) ↔
      compare (k+m) t = o ∨ o = .gt := by
  constructor
  · rintro ⟨rows,(rfl | ⟨z,tail,rfl⟩),h⟩
    · exact Or.inl ((saturated_rank k m t).symm.trans h)
    · exact Or.inr (h.symm.trans (two_carbon_rank k t z tail))
  · rintro (h | rfl)
    · exact ⟨_,Or.inl rfl,(saturated_rank k m t).trans h⟩
    · exact ⟨_,Or.inr ⟨1,[],rfl⟩,methylene_rank k t []⟩

/-- A descriptor with unaltered reference pairing requires two strict orders
of the same sign. A tie removes the descriptor. -/
def paired (a b : Ordering) : Prop :=
  (a = .gt ∧ b = .gt) ∨ (a = .lt ∧ b = .lt)

/-- For an r=k+2 ring carrying straight pendants of lengths t+1 and u+1,
every independently capped acyclic control keeps the ring-side pairing
exactly when the two pendant lengths differ by at most r−2. -/
theorem both_caps_invariant (k t u : Nat) :
    (∀ a b, WithPendant k (u+1) a → WithPendant k (t+1) b →
      paired (rankAgainst a t) (rankAgainst b u)) ↔ (t ≤ u+k ∧ u ≤ t+k) := by
  have possible (m n : Nat) : ∃ x, WithPendant k m x ∧ rankAgainst x n = .gt :=
    (pendant_outcomes k m n .gt).mpr (Or.inr rfl)
  constructor
  · intro h
    obtain ⟨a,ha,ga⟩ := possible (u+1) t
    obtain ⟨b,hb,gb⟩ := possible (t+1) u
    have l := h _ b (Or.inl rfl) hb
    have r := h a _ ha (Or.inl rfl)
    rw [gb] at l
    rw [ga] at r
    simp only [paired,rankAgainst,saturated_rank,and_true,reduceCtorEq,and_false,or_false,
      true_and,false_and,compare_gt_iff_gt] at l r
    constructor <;> omega
  · rintro ⟨l,r⟩ a b ha hb
    left
    have lgt : compare (k+(u+1)) t = .gt := compare_gt_iff_gt.mpr (by omega)
    have rgt : compare (k+(t+1)) u = .gt := compare_gt_iff_gt.mpr (by omega)
    obtain hl | hl := (pendant_outcomes k (u+1) t _).mp ⟨a,ha,rfl⟩ <;>
      obtain hr | hr := (pendant_outcomes k (t+1) u _).mp ⟨b,hb,rfl⟩ <;>
      simp_all

end TetraStereo.Engine.RingAlkeneReturnCaps

assert_kernel_only TetraStereo.Engine.RingAlkeneReturnCaps.saturated_rank
assert_kernel_only TetraStereo.Engine.RingAlkeneReturnCaps.two_carbon_rank
assert_kernel_only TetraStereo.Engine.RingAlkeneReturnCaps.attainable_orders
assert_kernel_only TetraStereo.Engine.RingAlkeneReturnCaps.pendant_outcomes
assert_kernel_only TetraStereo.Engine.RingAlkeneReturnCaps.both_caps_invariant
