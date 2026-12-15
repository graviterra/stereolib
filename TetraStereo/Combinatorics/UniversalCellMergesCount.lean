import TetraStereo.KernelOnly
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Set.Countable
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Archimedean

/-!
# Countably many strict path merger heights

For a fixed earlier level q, replacing either endpoint by another
member of its path class at q preserves every later path test. Thus
each pair of old classes determines at most one later threshold.
Strictness lets us take the union over rational earlier levels.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set

variable {X : Type} [TopologicalSpace X] (K : ℝ → Set X)

/-- Both points were present strictly before the merger. Attainment at
the threshold is left open. -/
def Jump (x y : X) (m : ℝ) :=
  (∃ t, t < m ∧ x ∈ K t ∧ y ∈ K t) ∧
    (∀ t, (JoinedIn (K t) x y → m ≤ t) ∧ (m < t → JoinedIn (K t) x y))

def jumps := {m | ∃ x y, Jump K x y m}

def jumpsAbove (q : ℝ) :=
  {m | q < m ∧ ∃ x ∈ K q, ∃ y ∈ K q, Jump K x y m}

variable (mono : Monotone K)
include mono

theorem jumpsAbove_finite (q : ℝ) (fin : Finite (ZerothHomotopy (K q))) :
    (jumpsAbove K q).Finite := by
  let H := jumpsAbove K q
  let label : K q → ZerothHomotopy (K q) := Quotient.mk (pathSetoid (K q))
  have witnesses (m : H) : ∃ x y : K q, Jump K x y m := by
    obtain ⟨x,hx,y,hy,h⟩ := m.property.2
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,h⟩
  choose x y jump using witnesses
  let tag (m : H) := (label (x m),label (y m))
  have connect {u v : K q} (eq : label u = label v) :
      JoinedIn (K q) u.val v.val :=
    (joinedIn_iff_joined u.property v.property).mpr (Quotient.exact eq)
  have le (m n : H) (h : tag m = tag n) : m.val ≤ n.val := by
    by_contra! lt
    obtain ⟨t,ht,ht'⟩ := exists_between lt
    have sub := mono (n.property.1.trans ht).le
    have left := (connect (congrArg Prod.fst h)).mono sub
    have right := (connect (congrArg Prod.snd h)).mono sub
    exact ht'.not_ge (((jump m).2 t).1
      ((left.trans (((jump n).2 t).2 ht)).trans right.symm))
  exact Finite.of_injective tag (fun m n h => Subtype.ext (le_antisymm (le m n h) (le n m h.symm)))

theorem jumps_countable (fin : ∀ t, Finite (ZerothHomotopy (K t))) :
    (jumps K).Countable := by
  apply (countable_iUnion (fun q : ℚ =>
    (jumpsAbove_finite K mono q (fin q)).countable)).mono
  rintro m ⟨x,y,h⟩
  obtain ⟨t,ht,hx,hy⟩ := h.1
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
  exact mem_iUnion.mpr ⟨q,hq',x,mono hq.le hx,y,mono hq.le hy,h⟩

assert_kernel_only jumpsAbove_finite
assert_kernel_only jumps_countable

end TetraStereo.Combinatorics.Universal.Cell
