import TetraStereo.Engine.RingClosureFocusInference

/-! Minimal prefix tests for the output of a whole ligand comparator on a
fixed occurrence tree. Addresses are relative to the root. -/
namespace TetraStereo.Engine.RingClosureFocusRegions
open RingClosureFocusInference (Address)

/-- Every real occurrence retains its real parent. -/
def Closed (vs : List Address) : Prop :=
  ∀ (p : Address) (i : Nat), p ++ [i] ∈ vs → p ∈ vs

/-- The addresses immediately below a change in the observed outcome. -/
def boundaries {α : Type} [DecidableEq α] (vs : List Address) (read : Address → α) : List Address :=
  (vs.filter fun p => decide (p ≠ [] ∧ read p ≠ read p.dropLast)).dedup

def locate (tests : List Address) (f : Address) : Address :=
  match tests with
  | [] => []
  | p :: ps =>
    let q := locate ps f
    if p <+: f ∧ q.length < p.length then p else q

private theorem prefix_locate (tests : List Address) (f : Address) : locate tests f <+: f := by
  induction tests with
  | nil => simp [locate]
  | cons p ps ih => rw [locate]; split <;> simp_all

private theorem longest {tests : List Address} {p f : Address} (hp : p ∈ tests) (pre : p <+: f) :
    p.length ≤ (locate tests f).length := by
  induction tests with
  | nil => contradiction
  | cons a ps ih =>
    rw [locate]
    split
    · rename_i cond
      rcases List.mem_cons.mp hp with rfl | tail
      · exact Nat.le_refl _
      · exact (ih tail).trans cond.2.le
    · rename_i cond
      rcases List.mem_cons.mp hp with rfl | tail
      · exact Nat.le_of_not_gt (fun h => cond ⟨pre,h⟩)
      · exact ih tail

private theorem locate_congr {tests : List Address} {f g : Address}
    (same : ∀ p ∈ tests, p <+: f ↔ p <+: g) : locate tests f = locate tests g := by
  induction tests with
  | nil => rfl
  | cons a ps ih =>
    have tail := ih fun p hp => same p (List.mem_cons_of_mem _ hp)
    simp only [locate,tail,same a List.mem_cons_self]

private theorem adjacent {p : Address} {i : Nat} {tests : List Address} (miss : p ++ [i] ∉ tests) :
    ∀ t ∈ tests, t <+: p ++ [i] ↔ t <+: p := by
  intro t ht
  have ne : t ≠ p ++ [i] := fun eqn => miss (eqn ▸ ht)
  simp only [List.prefix_concat_iff,ne,false_or]

/-- The precomputed outcome at the longest tested prefix gives the entire
ligand reading, including ties and unavailable readings. -/
theorem recover {α : Type} [DecidableEq α] {vs tests : List Address} (read : Address → α)
    (closed : Closed vs) (cover : ∀ p ∈ boundaries vs read, p ∈ tests) {f : Address}
    (real : f ∈ vs) : read (locate tests f) = read f := by
  induction f using List.reverseRecOn with
  | nil => rw [(prefix_locate tests []).eq_of_length_le (by simp)]
  | append_singleton p i ih =>
    by_cases yes : p ++ [i] ∈ tests
    · rw [(prefix_locate tests _).eq_of_length_le (longest yes (List.prefix_refl _))]
    · rw [locate_congr (adjacent yes),ih (closed p i real)]
      by_contra diff
      apply yes (cover _ ?_)
      simp [boundaries,real,Ne.symm diff]

def Sufficient {α : Type} (vs : List Address) (read : Address → α) (tests : List Address) : Prop :=
  ∀ f ∈ vs, ∀ g ∈ vs, (∀ t ∈ tests, t <+: f ↔ t <+: g) → read f = read g

/-- Any method whose focus information consists of these prefix tests needs
each edge at which the native reading changes. Those edges also suffice. -/
theorem sufficient_iff {α : Type} [DecidableEq α] (vs : List Address) (read : Address → α)
    (tests : List Address) (closed : Closed vs) :
    Sufficient vs read tests ↔ ∀ p ∈ boundaries vs read, p ∈ tests := by
  constructor
  · intro ok p member
    simp only [boundaries,List.mem_dedup,List.mem_filter,decide_eq_true_eq] at member
    induction p using List.reverseRecOn with
    | nil => exact False.elim (member.2.1 rfl)
    | append_singleton p i _ =>
      by_contra miss
      have same := ok _ member.1 p (closed _ _ member.1) (adjacent miss)
      exact member.2.2 (by simpa using same)
  · intro cover f hf g hg agree
    exact (recover read closed cover hf).symm.trans
      ((congrArg read (locate_congr agree)).trans (recover read closed cover hg))

end TetraStereo.Engine.RingClosureFocusRegions
assert_kernel_only TetraStereo.Engine.RingClosureFocusRegions.recover
assert_kernel_only TetraStereo.Engine.RingClosureFocusRegions.sufficient_iff
