import Std

/-!
Metric and two-hand comparisons for a two-rail ladder. Level zero is the
first donor, one bond from the focus. Each rung contracts a two-bond path
through sulfur. Rail edges alternate between a two-bond path through oxygen
and a single bond. A finite ladder embeds as a prefix of this graph.

The lemmas concern walks and Boolean hands. They assume the indicated
geometry and hands, without assigning chemical descriptors to an input graph.
-/

namespace TetraStereo.Combinatorics.PolycyclicDonorWords

/-- Bond count from donor level `k` to level `k+1` on the same rail. -/
def railCost (k : Nat) : Nat := if k % 2 = 0 then 2 else 1

theorem railCost_pos (k : Nat) : 0 < railCost k := by
  unfold railCost
  split <;> decide

/-- Depth from the focus along the straight rail. -/
def sphere : Nat → Nat
  | 0 => 1
  | k + 1 => sphere k + railCost k

/-- The donor with one-based index `k+1` occurs at sphere floor(3(k+1)/2). -/
theorem sphere_closed (k : Nat) : sphere k = (3 * (k+1)) / 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [sphere, ih, railCost]
    split <;> omega

/-- Walks start at the first donor on the given rail. The indices record end
level, end rail, depth including the focus bond, crossings, and the total
bond length traversed backwards along rails. -/
inductive Walk (start : Bool) : Nat → Bool → Nat → Nat → Nat → Prop
  | first : Walk start 0 start 1 0 0
  | advance {k s d c b} : Walk start k s d c b →
      Walk start (k+1) s (d + railCost k) c b
  | retreat {k s d c b} : Walk start (k+1) s d c b →
      Walk start k s (d + railCost k) c (b + railCost k)
  | rung {k s d c b} : Walk start k s d c b →
      Walk start k (!s) (d+2) (c+1) b

theorem straight (start : Bool) (k : Nat) :
    Walk start k start (sphere k) 0 0 := by
  induction k with
  | zero => exact .first
  | succ _ ih => exact .advance ih

/-- Every backwards bond is paid for again on the way forward. -/
theorem distance_identity {start k s d c b} (w : Walk start k s d c b) :
    d = sphere k + 2*c + 2*b := by
  induction w with
  | first => rfl
  | advance _ ih => simp only [sphere]; omega
  | retreat _ ih => simp only [sphere] at ih; omega
  | rung _ ih => omega

theorem distance_bound {start k s d c b} (w : Walk start k s d c b) :
    sphere k + 2*c ≤ d := by
  have := distance_identity w
  omega

theorem no_crossing_same_rail {start k s d c b} (w : Walk start k s d c b) :
    c = 0 → s = start := by
  induction w with
  | first => simp
  | advance _ ih => exact ih
  | retreat _ ih => exact ih
  | rung _ _ => omega

/-- A shortest walk stays on its original rail and spends no bonds on
crossings or retreat. Every retreat costs at least one bond. -/
theorem shortest_iff {start k s d c b} (w : Walk start k s d c b) :
    d = sphere k ↔ c = 0 ∧ b = 0 ∧ s = start := by
  have := distance_identity w
  constructor
  · intro hd
    have hc : c = 0 := by omega
    exact ⟨hc, by omega, no_crossing_same_rail w hc⟩
  · rintro ⟨hc, hb, _⟩
    omega

/-- If the straight-rail reference pairs agree at a level, they also agree
when both paths reach that level from the opposite rail. -/
theorem crossed_pair_agreement (leftRef rightRef left right : Bool) :
    ((left == leftRef) = (right == rightRef)) ↔
      ((right == leftRef) = (left == rightRef)) := by
  cases leftRef <;> cases rightRef <;> cases left <;> cases right <;> decide

/-- Equality of every normalized hand means equality of the two rail words
or one global inversion, as selected by the two references. -/
theorem normalized_words {ι : Type} (left right : ι → Bool) (l r : Bool) :
    (∀ i, (left i == l) = (right i == r)) ↔
      ∀ i, right i = (if l = r then left i else !(left i)) := by
  have point (x y : Bool) :
      ((x == l) = (y == r)) ↔ y = (if l = r then x else !x) := by
    cases l <;> cases r <;> cases x <;> cases y <;> decide
  exact ⟨fun h i => (point _ _).mp (h i), fun h i => (point _ _).mpr (h i)⟩

end TetraStereo.Combinatorics.PolycyclicDonorWords
