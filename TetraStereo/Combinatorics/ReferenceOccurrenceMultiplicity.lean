import Mathlib.Data.List.Count

/-! Exact multiplicities for reference-bearing occurrences in a finite ranked
hierarchy. A via-step records an earlier-rule rank. Alternatives may share an
entire continuation. A terminal duplicate with no auxiliary hand is empty. -/

namespace TetraStereo.Combinatorics.ReferenceOccurrenceMultiplicity

abbrev Observation := List Nat × Bool

inductive Family where
  | empty
  | donor (hand : Bool)
  | via (rank : Nat) (tail : Family)
  | branches (left right : Family)
  | copies (slots : Nat) (tail : Family)

def Family.expanded : Family → List Observation
  | .empty => []
  | .donor h => [([], h)]
  | .via r tail => tail.expanded.map (fun o => (r :: o.1, o.2))
  | .branches a b => a.expanded ++ b.expanded
  | .copies n tail => (List.replicate n tail.expanded).flatten

/-- Count without materializing any of the repeated continuations. -/
def Family.votes : Family → (Observation → Bool) → Nat
  | .empty, _ => 0
  | .donor h, p => if p ([], h) then 1 else 0
  | .via r tail, p => tail.votes (fun o => p (r :: o.1, o.2))
  | .branches a b, p => a.votes p + b.votes p
  | .copies n tail, p => n * tail.votes p

/-- Holds for every filter, hence simultaneously for each rank word and
either hand. Picking any earliest occupied reference class preserves both
counts, including repeated arrivals bearing different occurrence hands. -/
theorem votes_eq_expanded (f : Family) (p : Observation → Bool) :
    f.votes p = f.expanded.countP p := by
  induction f generalizing p with
  | empty => simp [Family.votes, Family.expanded]
  | donor h => simp [Family.votes, Family.expanded, List.countP_cons]
  | via r t ih =>
    simpa [Family.votes, Family.expanded, Function.comp_def] using (ih (fun o => p (r :: o.1, o.2)))
  | branches a b ia ib => simp [Family.votes, Family.expanded, ia, ib]
  | copies n t ih =>
    simp [Family.votes, Family.expanded, ih]

/-- Any positive common multiplicity preserves both the majority and the
balanced case, however many ring paths contribute to that factor. -/
theorem shared_factor (n r s : Nat) (h : 0 < n) :
    (n * r < n * s ↔ r < s) ∧ (n * r = n * s ↔ r = s) :=
  ⟨Nat.mul_lt_mul_left h, Nat.mul_right_inj (Nat.ne_of_gt h)⟩

end TetraStereo.Combinatorics.ReferenceOccurrenceMultiplicity
