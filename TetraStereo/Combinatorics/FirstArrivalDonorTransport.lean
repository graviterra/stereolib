import Mathlib.Combinatorics.SimpleGraph.Walks.Operations

/-! First arrivals within a root ray and parity transport between exchanged donor
occurrences. Take the graph below to be the induced graph with the focus removed,
and start at the ray's first atom. -/
namespace TetraStereo.Combinatorics.FirstArrivalDonorTransport

variable {V : Type*} {G : SimpleGraph V} {start earlier donor : V}

/-- A physical edge from an earlier atom bypasses every intervening bond of a
detour to the donor. The shortcut keeps the entire access walk unchanged. -/
theorem bypass_shorter (access : G.Walk start earlier) (detour : G.Walk earlier donor)
    (edge : G.Adj earlier donor) (long : 1 < detour.length) :
    (access.concat edge).length < (access.append detour).length := by
  rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_append]
  exact Nat.add_lt_add_left long _

/-- On a shortest arrival, an earlier atom adjacent to the donor can only
be its immediate predecessor. The access/detour split selects the particular
earlier occurrence, so the statement applies at any position of the walk. -/
theorem adjacent_suffix_length (access : G.Walk start earlier) (suffix : G.Walk earlier donor)
    (shortest : ∀ q : G.Walk start donor, (access.append suffix).length ≤ q.length)
    (edge : G.Adj earlier donor) : suffix.length = 1 := by
  have upper := shortest (access.concat edge)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat] at upper
  cases suffix with
  | nil => exact (G.loopless.irrefl _ edge).elim
  | cons _ tail => simp only [SimpleGraph.Walk.length_cons] at upper ⊢; omega

/-- The permutation of tied ports may change at each occurrence. If both
exchanged occurrences undergo the same change, their normalized bits match
precisely when their physical twist agrees with the reference pair's twist.
The references may themselves undergo a different common change. -/
theorem normalized_agreement_iff (left right leftRef rightRef flip refFlip : Bool) :
    (((left ^^ flip) == (leftRef ^^ refFlip)) = ((right ^^ flip) == (rightRef ^^ refFlip))) ↔
      (left ^^ right) = (leftRef ^^ rightRef) := by
  cases left <;> cases right <;> cases leftRef <;> cases rightRef <;>
    cases flip <;> cases refFlip <;> decide

/-- Any equally short access to a merged vertex can take the old suffix and
still reach the target on a shortest walk. The access itself is shortest. -/
theorem replace_shortest_prefix (access other : G.Walk start earlier)
    (tail : G.Walk earlier donor)
    (minimal : ∀ q : G.Walk start donor, (access.append tail).length ≤ q.length)
    (equal : other.length = access.length) :
    (∀ p : G.Walk start earlier, other.length ≤ p.length) ∧
    (∀ q : G.Walk start donor, (other.append tail).length ≤ q.length) := by
  constructor
  · intro p
    have h := minimal (p.append tail)
    simpa only [SimpleGraph.Walk.length_append, Nat.add_le_add_iff_right, equal] using h
  · intro q
    simpa only [SimpleGraph.Walk.length_append, equal] using minimal q

/-- The inherited order of two distinct paths at the same depth survives
any continuations, even when the two onward port lists have different ranks. -/
theorem earlier_prefix_stays_earlier {α : Type*} {r : α → α → Prop}
    {left right : List α} (first : List.Lex r left right)
    (sameDepth : left.length = right.length) (xs ys : List α) :
    List.Lex r (left ++ xs) (right ++ ys) := by
  induction first with
  | nil => simp at sameDepth
  | rel h => exact .rel h
  | cons h ih => exact .cons (ih (by simpa using sameDepth))

end TetraStereo.Combinatorics.FirstArrivalDonorTransport
