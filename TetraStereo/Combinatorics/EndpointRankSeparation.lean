import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Push

/-! # When a finite binary comparison admits independent arm ranks

For fixed left and right state spaces, an endpoint table records a Boolean
outcome for every pair. Independent scalar ranks realize the table exactly
when the sets of true columns form a chain under inclusion, equivalently when
no two rows and columns form a checkerboard. This concerns the supplied table
and the chosen decomposition into arm states.
-/
namespace TetraStereo.Combinatorics.EndpointRankSeparation

variable {L R : Type*} (Z : L → R → Bool)

/-- Every column marked true in the first row is also true in the second. -/
def RowSubset (x x' : L) : Prop := ∀ y, Z x y = true → Z x' y = true

def Nested : Prop := ∀ x x', RowSubset Z x x' ∨ RowSubset Z x' x

/-- The two diagonal entries are true, and both off-diagonal entries are false.
Swapping the two columns includes the other checkerboard orientation. -/
def Checkerboard : Prop :=
  ∃ x x' y y', Z x y = true ∧ Z x' y = false ∧ Z x y' = false ∧ Z x' y' = true

/-- Each left or right state has a single integer rank across all its partners. -/
def HasRanks : Prop :=
  ∃ (a : L → ℤ) (b : R → ℤ), ∀ x y, Z x y = true ↔ b y < a x

/-- A checkerboard is precisely a witness of incomparable rows, without
a finiteness assumption. -/
theorem nested_iff_no_checkerboard : Nested Z ↔ ¬ Checkerboard Z := by
  classical
  constructor
  · intro h ⟨x,x',y,y',hxy,hxy₁,hxy₂,hx'y'⟩
    cases h x x' with
    | inl hs => simpa [hxy₁] using hs y hxy
    | inr hs => simpa [hxy₂] using hs y' hx'y'
  · intro hc x x'
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := hn
    unfold RowSubset at h₁ h₂
    push_neg at h₁ h₂
    obtain ⟨y, hy, hy'⟩ := h₁
    obtain ⟨y', hz', hz⟩ := h₂
    exact hc ⟨x,x',y,y',hy, by simpa using hy', by simpa using hz, hz'⟩

theorem nested_of_ranks : HasRanks Z → Nested Z := by
  rintro ⟨a,b,h⟩ x x'
  rcases le_total (a x) (a x') with hx | hx
  · exact Or.inl fun y hy => (h x' y).2 (((h x y).1 hy).trans_le hx)
  · exact Or.inr fun y hy => (h x y).2 (((h x' y).1 hy).trans_le hx)

variable [Fintype L] [Fintype R]

/-- The row neighborhood as a finite set of columns. -/
def trueColumns (x : L) : Finset R := Finset.univ.filter fun y => Z x y = true

/-- One plus the true-row cardinality. The positive offset handles universal columns. -/
def leftRank (x : L) : ℕ := (trueColumns Z x).card + 1

/-- The highest rank of a row which excludes the column, defaulting to zero. -/
def rightRank (y : R) : ℕ :=
  (Finset.univ.filter fun x => Z x y = false).sup (leftRank Z)

omit [Fintype L] in
private theorem strictly_smaller_of_excludes (h : Nested Z) {x x' : L} {y : R}
    (hin : Z x y = true) (hout : Z x' y = false) :
    (trueColumns Z x').card < (trueColumns Z x).card := by
  have hns : ¬ RowSubset Z x x' := by
    intro hs
    simpa [hout] using hs y hin
  have hs := (h x x').resolve_left hns
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    simpa [trueColumns] using hs v (by simpa [trueColumns] using hv)
  · intro he
    have hm : y ∈ trueColumns Z x := by simpa [trueColumns] using hin
    rw [← he] at hm
    simp [trueColumns, hout] at hm

/-- Explicit natural ranks realize every entry of a nested table. -/
theorem realizes_table (h : Nested Z) (x : L) (y : R) :
    Z x y = true ↔ rightRank Z y < leftRank Z x := by
  constructor
  · intro hin
    change (Finset.univ.filter fun u => Z u y = false).sup (leftRank Z) <
      (trueColumns Z x).card + 1
    apply Nat.lt_succ_of_le
    apply Finset.sup_le
    intro u hu
    have hout : Z u y = false := (Finset.mem_filter.mp hu).2
    exact strictly_smaller_of_excludes Z h hin hout
  · intro hr
    by_contra hn
    have hf : Z x y = false := by simpa using hn
    have hm : x ∈ Finset.univ.filter (fun u => Z u y = false) := by simp [hf]
    exact (not_lt_of_ge (Finset.le_sup (f := leftRank Z) hm)) hr

/-- The nested criterion is constructive at the level of the finite table;
integer ranks can additionally put every false outcome strictly below its partner. -/
theorem strict_ranks_of_nested (h : Nested Z) :
    ∃ (a : L → ℤ) (b : R → ℤ), ∀ x y,
      (Z x y = true ↔ b y < a x) ∧ (Z x y = false ↔ a x < b y) := by
  refine ⟨fun x => 2 * (leftRank Z x : ℤ), fun y => 2 * (rightRank Z y : ℤ) + 1, ?_⟩
  intro x y
  have hr := realizes_table Z h x y
  cases hv : Z x y <;> simp [hv] at hr ⊢ <;> omega

theorem ranks_iff_nested : HasRanks Z ↔ Nested Z := by
  refine ⟨nested_of_ranks Z, ?_⟩
  intro h
  obtain ⟨a,b,hab⟩ := strict_ranks_of_nested Z h
  exact ⟨a,b,fun x y => (hab x y).1⟩

/-- Independent scalar ranks exist precisely in the absence of a 2-by-2 obstruction. -/
theorem ranks_iff_no_checkerboard : HasRanks Z ↔ ¬ Checkerboard Z :=
  (ranks_iff_nested Z).trans (nested_iff_no_checkerboard Z)

end TetraStereo.Combinatorics.EndpointRankSeparation
