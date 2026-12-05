import TetraStereo.Engine.RingRationalLigand
import TetraStereo.Engine.RingAlkeneReturnCaps

/-! Deductions from observations bounding an unknown ring-arm Rule 1a key.
The key can be any sparse rational table, including one that ties at Rule 1a. -/
namespace TetraStereo.Engine.RingAlkenePriorityTransfer
open TetraStereo.Engine TetraStereo.OneCenter RawMolecule RingRationalLigand
open private instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
private local instance tableTrans : Std.TransCmp compareTable := instTransCmpTableCompareTable

/-- A ring known to be at least as senior as the reference beats a test ligand
for every compatible key precisely when the reference itself beats that ligand. -/
theorem lower_bound_exact (reference test : Table) :
    (∀ ring, (compareTable ring reference).isGE → compareTable ring test = .gt) ↔
      compareTable reference test = .gt := by
  constructor
  · intro all; exact all reference (by simp [Std.ReflCmp.compare_self])
  · intro order ring bound; exact Std.TransCmp.gt_of_isGE_of_gt bound order

/-- With an upper and a lower observation, the endpoints themselves realize
both extremal comparisons. In particular, any strict inference beyond these
bounds needs additional assumptions on the return construction. -/
def Between (lo hi ring : Table) : Prop :=
  (compareTable hi ring).isGE ∧ (compareTable ring lo).isGE

theorem interval_exact (lo hi test : Table) (consistent : (compareTable hi lo).isGE) :
    ((∀ ring, Between lo hi ring → compareTable ring test = .gt) ↔ compareTable lo test = .gt) ∧
    ((∀ ring, Between lo hi ring → compareTable test ring = .gt) ↔ compareTable test hi = .gt) := by
  have self (a : Table) : (compareTable a a).isGE := by simp [Std.ReflCmp.compare_self]
  exact ⟨⟨fun h => h lo ⟨consistent,self _⟩,
    fun h _ bounds => Std.TransCmp.gt_of_isGE_of_gt bounds.2 h⟩,
    ⟨fun h => h hi ⟨self _,consistent⟩,
    fun h _ bounds => Std.TransCmp.gt_of_gt_of_isGE h bounds.1⟩⟩

/-- Even the ring table may change across molecules, provided the ring on
the test graph is at least as senior as it was on the reference graph. -/
theorem transport {sourceRing testRing reference test : Table}
    (ringBound : (compareTable testRing sourceRing).isGE)
    (observed : (compareTable sourceRing reference).isGE)
    (pendantBound : compareTable reference test = .gt) : compareTable testRing test = .gt :=
  Std.TransCmp.gt_of_isGE_of_gt (Std.TransCmp.isGE_trans ringBound observed) pendantBound

/-- A reported win can have been decided by a later sequence rule. Its weak
Rule 1a bound alone forces every shorter straight pendant to lose strictly.
For any other length the reference profile itself is a countermodel to
strict transfer. The index counts methylenes before the terminal methyl. -/
theorem shorter_exact (w t : Nat) :
    let alkyl := fun n => RingMonoalkeneReport.Exocyclic.chainProfile n [1,1,1]
    (∀ cap : List (List Nat), (compare cap (alkyl w)).isGE →
      compare cap (alkyl t) = .gt) ↔ t < w := by
  dsimp only
  have order := RingAlkeneReturnCaps.saturated_rank 0 w t
  simp only [Nat.zero_add] at order
  constructor
  · intro h
    have witness := h (RingMonoalkeneReport.Exocyclic.chainProfile w [1,1,1])
      (by simp [Std.ReflCmp.compare_self])
    rw [order, compare_gt_iff_gt] at witness
    exact witness
  · intro smaller cap bound
    exact Std.TransCmp.gt_of_isGE_of_gt bound (order.trans (compare_gt_iff_gt.mpr smaller))

/-- The children available at a real return to the H-bearing opposite carbon
are two separate copies of the starting carbon and one H. Select any subset,
sort by atomic number, and pad absent slots with zero. -/
def retainedRow (closure pi hydrogen : Bool) : List Nat :=
  if closure && pi then [6,6,hydrogen.toNat]
  else if closure || pi then [6,hydrogen.toNat,0] else [hydrogen.toNat,0,0]

def pruningOrder (k t : Nat) (closure pi hydrogen : Bool) (later : List (List Nat)) :=
  compare (RingMonoalkeneReport.Exocyclic.chainProfile k (retainedRow closure pi hydrogen) ++ later)
    (RingMonoalkeneReport.Exocyclic.chainProfile t [1,1,1])

/-- Two chain lengths suffice to measure the number of retained carbons.
Shorter chains end before this row. The first diagnostic chain tests for
either carbon, and all longer chains test for both. H and all later rows
are invisible in these comparisons. -/
theorem pruning_signature (k t : Nat) (c p h : Bool) (later : List (List Nat)) :
    pruningOrder k t c p h later =
      (if t < k then .gt else if t = k then
        (if c || p then .gt else .lt) else (if c && p then .gt else .lt)) := by
  induction k generalizing t with
  | zero =>
    cases t <;> cases c <;> cases p <;> cases h <;> rfl
  | succ k ih =>
    cases t with
    | zero => rfl
    | succ t =>
      change pruningOrder k t c p h later = _
      simpa only [Nat.succ_lt_succ_iff,Nat.succ.injEq] using ih t

/-- Exact observational equivalence. Two prunings agree on every straight
chain iff they retain the same number of carbon copies. -/
theorem indistinguishable_iff (k : Nat) (c p h c' p' h' : Bool)
    (later later' : List (List Nat)) :
    (∀ t, pruningOrder k t c p h later = pruningOrder k t c' p' h' later') ↔
      c.toNat + p.toNat = c'.toNat + p'.toNat := by
  simp only [pruning_signature]
  constructor
  · intro all
    have eitherCarbon := all k
    have bothCarbons := all (k+1)
    clear all
    cases c <;> cases p <;> cases c' <;> cases p' <;> simp_all
  · intro count t
    cases c <;> cases p <;> cases c' <;> cases p' <;> simp_all

/-- A ring-senior assignment against any chain continuing at the return
requires both carbon copies, even if the observation only gives a weak
Rule 1a bound. Every retention of both copies also suffices. -/
theorem both_copies_iff {k t : Nat} (long : k < t) (c p h : Bool) (later : List (List Nat)) :
    (pruningOrder k t c p h later).isGE ↔ c = true ∧ p = true := by
  rw [pruning_signature]
  simp only [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt long)),if_neg (Ne.symm (Nat.ne_of_lt long))]
  cases c <;> cases p <;> decide

end TetraStereo.Engine.RingAlkenePriorityTransfer

assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.lower_bound_exact
assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.interval_exact
assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.transport
assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.shorter_exact
assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.pruning_signature
assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.indistinguishable_iff
assert_kernel_only TetraStereo.Engine.RingAlkenePriorityTransfer.both_copies_iff
