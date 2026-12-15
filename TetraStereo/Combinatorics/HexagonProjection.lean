import TetraStereo.Combinatorics.HexagonStripTransfer
import TetraStereo.Combinatorics.HexagonCollision
import TetraStereo.Combinatorics.HexagonRealize

/-!
# An arbitrarily large obstruction to reconstructing ring hands from their projections

The upper bound treats *every* three-dimensional placement satisfying the ideal
local data, even if its edges can pass through each other. The positive direction
constructs actual coordinates on the same strip, with all site distances at least
one. The only variable parameter is k. There are no hypotheses about an oracle,
the existence of realizations, or the accuracy of a planar model.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

def lengthFor (k : ℕ) := 12*(11*(k+2))

def prescription (k : ℕ) := target (11*(k+2))

def Matches (L : ℕ) (A X : ℕ → V) (w : ℕ → Bool) : Prop :=
  ∀ i, i+2 ≤ L → hand A X i = w i

/-- A specific pair of distinct rail indices must have the same coordinates. -/
theorem forced_collision (k : ℕ) {A X B : ℕ → V} (h : Ideal (lengthFor k) A X B)
    (hw : Matches (lengthFor k) A X (prescription k)) :
    A (122*(k+2)) = A (10*(k+2)) := by
  apply rail_collision (by omega)
  intro i hi
  have hi' : i+2 < lengthFor k := hi
  rw [h.recurrence i hi', hw i hi'.le, hw (i+1) hi']
  rfl

/-- The witness may depend on the queried set, not on any order or
geometric locality of its indices. All queried sites are fixed at once. -/
theorem extend_restriction {k : ℕ} {S : Finset ℕ} (hs : S.card ≤ k) :
    ∃ A X B, Ideal (lengthFor k) A X B ∧ Separated (lengthFor k) A X B ∧
      ∀ i ∈ S, i+2 ≤ lengthFor k → hand A X i = prescription k i := by
  obtain ⟨r,hr,avoid⟩ := spare_correction hs
  have ha : 5+11*r+9 ≤ 11*(k+2) := by omega
  obtain ⟨A,X,B,h,hsep,hw⟩ := realize (L := lengthFor k) (w := repair (11*(k+2)) (5+11*r))
    (fun i _ => repair_small _ _ i)
    (fun i _ => repair_adjacent ha i)
    (fun _ _ _ _ hij hji => repair_window ha hij hji)
  refine ⟨A,X,B,h,hsep,?_⟩
  intro i hi hlim
  exact (hw i hlim).trans (unchanged ha (by omega) hlim (avoid i hi))

/-- Projection onto any k entries of a fixed finite list of hands admits
the requested values. Outside this list there are no observed bits. -/
def Passes (L k : ℕ) (R : (ℕ → Bool) → Prop) (w : ℕ → Bool) : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.range (L-1) → S.card ≤ k →
    ∃ v, R v ∧ ∀ i ∈ S, v i = w i

def WithSpacing (L : ℕ) (v : ℕ → Bool) : Prop :=
  ∃ A X B, Ideal L A X B ∧ Separated L A X B ∧ Matches L A X v

def WithDistinctRail (L : ℕ) (v : ℕ → Bool) : Prop :=
  ∃ A X B, Ideal L A X B ∧ (∀ i j, i < j → j ≤ L → A i ≠ A j) ∧ Matches L A X v

theorem passes_with_spacing (k : ℕ) :
    Passes (lengthFor k) k (WithSpacing (lengthFor k)) (prescription k) := by
  intro S hS hs
  obtain ⟨A,X,B,h,sep,ext⟩ := extend_restriction hs
  refine ⟨hand A X, ⟨A,X,B,h,sep,fun _ _ => rfl⟩, ?_⟩
  intro i hi
  have hh := Finset.mem_range.mp (hS hi)
  exact ext i hi (by omega)

theorem impossible_distinct_rail (k : ℕ) :
    ¬ WithDistinctRail (lengthFor k) (prescription k) := by
  rintro ⟨A,X,B,h,hinj,hw⟩
  exact hinj (10*(k+2)) (122*(k+2)) (by omega) (by unfold lengthFor; omega)
    (forced_collision k h hw).symm

/-- This applies to any geometric interpretation intermediate between
unit-separated realizations and those merely injective on the first rail. -/
theorem unbounded_projection (k : ℕ) (R : (ℕ → Bool) → Prop)
    (lo : ∀ v, WithSpacing (lengthFor k) v → R v)
    (hi : ∀ v, R v → WithDistinctRail (lengthFor k) v) :
    Passes (lengthFor k) k R (prescription k) ∧ ¬ R (prescription k) := by
  refine ⟨?_, fun h => impossible_distinct_rail k (hi _ h)⟩
  intro S hS hs
  obtain ⟨v,hv,he⟩ := passes_with_spacing k S hS hs
  exact ⟨v,lo _ hv,he⟩

/-- The lower relation itself supplies a concrete unconditional example. -/
theorem unbounded_separated (k : ℕ) :
    Passes (lengthFor k) k (WithSpacing (lengthFor k)) (prescription k) ∧
      ¬ WithSpacing (lengthFor k) (prescription k) := by
  apply unbounded_projection k _ (fun _ h => h)
  rintro v ⟨A,X,B,h,hs,hw⟩
  refine ⟨A,X,B,h,?_,hw⟩
  intro i j hij hj he
  have hf := hs i j hij hj (A i) (A j) (.inl rfl) (.inl rfl)
  rw [he, sub_self, norm_zero] at hf
  exact (not_le.mpr zero_lt_one) hf

assert_kernel_only forced_collision
assert_kernel_only extend_restriction
assert_kernel_only passes_with_spacing
assert_kernel_only impossible_distinct_rail
assert_kernel_only unbounded_projection
assert_kernel_only unbounded_separated

end TetraStereo.Combinatorics.HexagonStrip
