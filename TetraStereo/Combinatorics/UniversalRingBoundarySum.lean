import TetraStereo.KernelOnly
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting finite measurements in disjoint pieces

A cover by disjoint neighborhoods counts all nearby realizations. When
each piece persists, the count stays constant precisely if none splits.
The argument works for arbitrary finite sets, including the empty ones.
-/

namespace TetraStereo.Combinatorics.RingBoundary

variable {X : Type*} {s t : Set X}

/-- Count each point of the covered set in its unique piece. -/
theorem sum_pieces (hs : s.Finite) (ht : t.Finite) (U : X → Set X)
    (dis : s.PairwiseDisjoint U) (cov : ∀ z ∈ t, ∃ x ∈ s, z ∈ U x) :
    t.ncard = ∑ x ∈ hs.toFinset, (U x ∩ t).ncard := by
  classical
  have fin (x : X) : (U x ∩ t).Finite := ht.subset Set.inter_subset_right
  let V := fun x => (fin x).toFinset
  have pd : (hs.toFinset : Set X).PairwiseDisjoint V := by
    intro i hi j hj ne
    have h : Disjoint (U i) (U j) := dis (by simpa using hi) (by simpa using hj) ne
    refine Finset.disjoint_left.mpr ?_
    intro z zi zj
    have hz : z ∈ U i ∩ t := by simpa [V] using zi
    have hz' : z ∈ U j ∩ t := by simpa [V] using zj
    exact Set.disjoint_left.mp h hz.1 hz'.1
  have eq : ht.toFinset = hs.toFinset.biUnion V := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, V, Set.mem_inter_iff]
    constructor
    · intro hz
      obtain ⟨x, hx, he⟩ := cov z hz
      exact ⟨x, hx, he, hz⟩
    · rintro ⟨_, _, _, hz⟩
      exact hz
  rw [Set.ncard_eq_toFinset_card t ht, eq, Finset.card_biUnion pd]
  exact Finset.sum_congr rfl fun x _ => (Set.ncard_eq_toFinset_card _ (fin x)).symm

/-- If every piece survives, unchanged total size means exactly one point per piece. -/
theorem sum_eq_iff (hs : s.Finite) (ht : t.Finite) (U : X → Set X)
    (dis : s.PairwiseDisjoint U) (cov : ∀ z ∈ t, ∃ x ∈ s, z ∈ U x)
    (pos : ∀ x ∈ s, (U x ∩ t).Nonempty) :
    t.ncard = s.ncard ↔ ∀ x ∈ s, (U x ∩ t).Subsingleton := by
  classical
  have fin (x : X) : (U x ∩ t).Finite := ht.subset Set.inter_subset_right
  have hpos (x) (hx : x ∈ hs.toFinset) : 1 ≤ (U x ∩ t).ncard :=
    (Set.ncard_pos (fin x)).mpr (pos x (by simpa using hx))
  have ones : s.ncard = ∑ _ ∈ hs.toFinset, (1 : ℕ) := by
    rw [Set.ncard_eq_toFinset_card s hs, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  rw [sum_pieces hs ht U dis cov, ones, eq_comm, Finset.sum_eq_sum_iff_of_le hpos]
  constructor
  · intro h x hx
    letI : Finite (U x ∩ t : Set X) := (fin x).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mp (h x (by simpa using hx)).ge
  · intro h x hx
    letI : Finite (U x ∩ t : Set X) := (fin x).to_subtype
    exact le_antisymm (hpos x hx) (Set.ncard_le_one_iff_subsingleton.mpr (h x (by simpa using hx)))

assert_kernel_only sum_pieces
assert_kernel_only sum_eq_iff

end TetraStereo.Combinatorics.RingBoundary
