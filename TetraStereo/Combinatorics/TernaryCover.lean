import Mathlib.Data.Fintype.Pi
import TetraStereo.Combinatorics.ExactCoverParity

/-! # Exact cover from ternary incidence equations

A coefficient is its representative in `Fin 3`. A row with coefficient
two contributes twice to each modular equation but costs its size only
once. No assumption about row sizes or containment is needed for the
support bound. The counting result excludes empty rows, since both
nonzero coefficients on such a row would have the same effect.
-/

namespace TetraStereo.Combinatorics.TernaryCover

open ExactCoverParity

variable {I X : Type*} [Fintype I] [DecidableEq X]

/-- Indices with nonzero coefficients. Repeated rows remain distinct. -/
def support (a : I → Fin 3) : Finset I := Finset.univ.filter (fun i => a i ≠ 0)

@[simp] theorem mem_support {a : I → Fin 3} {i : I} : i ∈ support a ↔ a i ≠ 0 := by
  simp [support]

/-- Each required item receives total coefficient one modulo three. -/
def Balanced (U : Finset X) (sets : I → Finset X) (a : I → Fin 3) : Prop :=
  ∀ u ∈ U, (∑ i ∈ Finset.univ.filter (fun i => u ∈ sets i), (a i).val) % 3 = 1

instance decidableBalanced (U : Finset X) (sets : I → Finset X) (a : I → Fin 3) :
    Decidable (Balanced U sets a) := by
  unfold Balanced
  infer_instance

private theorem omit_zeros (sets : I → Finset X) (a : I → Fin 3) (u : X) :
    (∑ i ∈ Finset.univ.filter (fun i => u ∈ sets i), (a i).val) =
      ∑ i ∈ (support a).filter (fun i => u ∈ sets i), (a i).val := by
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i hi miss
    have zero : a i = 0 := by
      by_contra nz
      exact miss (Finset.mem_filter.mpr ⟨mem_support.mpr nz, (Finset.mem_filter.mp hi).2⟩)
    rw [zero]
    rfl

private theorem covered {U : Finset X} {sets : I → Finset X} {a : I → Fin 3}
    (h : Balanced U sets a) : ∀ u ∈ U, 1 ≤ occurrences sets (support a) u := by
  intro u hu
  have eq := h u hu
  rw [omit_zeros] at eq
  unfold occurrences
  by_contra small
  have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos small)
  simp [empty] at eq

/-- Even without a cost constraint, the modular equations force the
unweighted support cost to be at least the number of items. -/
theorem support_lower {U : Finset X} {sets : I → Finset X} {a : I → Fin 3}
    (h : Balanced U sets a) : U.card ≤ cost sets (support a) := by
  have lower : U.card ≤ ∑ u ∈ U, occurrences sets (support a) u := by
    simpa using Finset.sum_le_sum (covered h)
  rw [cost_decomposition U]
  exact lower.trans (Nat.le_add_right _ _)

/-- The ordinary integer sum counting a coefficient two twice is bounded
below as well. Neither estimate assumes exact coverage. -/
theorem weighted_lower {U : Finset X} {sets : I → Finset X} {a : I → Fin 3}
    (h : Balanced U sets a) : U.card ≤ ∑ i, (a i).val * (sets i).card := by
  refine (support_lower h).trans ?_
  unfold cost support
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with nz
  · have pos : 1 ≤ (a i).val := by
      by_contra small
      exact nz (Fin.ext (Nat.eq_zero_of_not_pos small))
    simpa only [one_mul] using Nat.mul_le_mul_right (sets i).card pos
  · exact Nat.zero_le _

/-- Under exact coverage the modular equation at an item reads off the
unique selected coefficient there. Empty rows have no such equation. -/
theorem balanced_of_exact_iff {U : Finset X} {sets : I → Finset X} {a : I → Fin 3}
    (h : ExactCover U sets (support a)) :
    Balanced U sets a ↔ ∀ i ∈ support a, (sets i).Nonempty → a i = 1 := by
  have single (u : X) (hu : u ∈ U) (i : I) (hi : i ∈ support a) (hit : u ∈ sets i) :
      (support a).filter (fun j => u ∈ sets j) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hj => (h.2 u hu).unique hj ⟨hi, hit⟩, fun eq => eq.symm ▸ And.intro hi hit⟩
  constructor
  · rintro bal i hi ⟨u, hit⟩
    have hu := h.1 i hi hit
    have eq := bal u hu
    rw [omit_zeros, single u hu i hi hit, Finset.sum_singleton, Nat.mod_eq_of_lt (a i).isLt] at eq
    exact Fin.ext eq
  · intro ones u hu
    obtain ⟨i, ⟨hi, hit⟩, _⟩ := h.2 u hu
    rw [omit_zeros, single u hu i hi hit, Finset.sum_singleton, ones i hi ⟨u, hit⟩]
    rfl

/-- At or below the cost bound every item has exactly one incident row.
This holds even when some candidates contain items outside the universe. -/
theorem detection_iff (U : Finset X) (sets : I → Finset X) (a : I → Fin 3) :
    Balanced U sets a ∧ cost sets (support a) ≤ U.card ↔
      ExactCover U sets (support a) ∧ ∀ i ∈ support a, (sets i).Nonempty → a i = 1 := by
  constructor
  · rintro ⟨bal, bound⟩
    have upper := bound
    rw [cost_decomposition U] at upper
    have lower : U.card ≤ ∑ u ∈ U, occurrences sets (support a) u := by
      simpa using Finset.sum_le_sum (covered bal)
    have once := (sum_eq_card_iff U _ (covered bal)).mp (by omega)
    have exactS : ExactCover U sets (support a) := by
      apply (exactCover_iff U sets _).mpr
      refine ⟨?_, bound⟩
      intro u hu
      rw [once u hu]
    exact ⟨exactS, (balanced_of_exact_iff exactS).mp bal⟩
  · rintro ⟨exactS, ones⟩
    exact ⟨(balanced_of_exact_iff exactS).mpr ones, ((exactCover_iff U sets _).mp exactS).2⟩

variable [DecidableEq I]

/-- Assign coefficient one to each chosen index and zero elsewhere. -/
def indicator (s : Finset I) (i : I) : Fin 3 := if i ∈ s then 1 else 0

@[simp] theorem support_indicator (s : Finset I) : support (indicator s) = s := by
  ext i
  simp [indicator]

theorem indicator_iff (U : Finset X) (sets : I → Finset X) (s : Finset I) :
    Balanced U sets (indicator s) ∧ cost sets s ≤ U.card ↔ ExactCover U sets s := by
  have eq := detection_iff U sets (indicator s)
  rw [support_indicator] at eq
  exact eq.trans ⟨And.left, fun h => ⟨h, fun i hi _ => if_pos hi⟩⟩

/-- For nonempty rows, support and indicator are mutually inverse on
the accepted coefficient vectors and the indexed exact covers. -/
theorem count_eq (U : Finset X) (sets : I → Finset X) (nonempty : ∀ i, (sets i).Nonempty) :
    (Finset.univ.filter (fun a : I → Fin 3 =>
      Balanced U sets a ∧ cost sets (support a) ≤ U.card)).card =
    ((Finset.univ : Finset I).powerset.filter (ExactCover U sets)).card := by
  refine Finset.card_bij' (fun a _ => support a) (fun s _ => indicator s) ?_ ?_ ?_ ?_
  · intro a ha
    have exactS := ((detection_iff U sets a).mp (Finset.mem_filter.mp ha).2).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), exactS⟩
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [support_indicator, indicator_iff]
    exact (Finset.mem_filter.mp hs).2
  · intro a ha
    have ones := ((detection_iff U sets a).mp (Finset.mem_filter.mp ha).2).2
    funext i
    by_cases hi : i ∈ support a
    · exact (if_pos hi).trans (ones i hi (nonempty i)).symm
    · have zero : a i = 0 := by simpa using hi
      exact (if_neg hi).trans zero.symm
  · exact fun s _ => support_indicator s

end TetraStereo.Combinatorics.TernaryCover

assert_kernel_only TetraStereo.Combinatorics.TernaryCover.mem_support
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.support_lower
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.weighted_lower
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.balanced_of_exact_iff
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.detection_iff
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.support_indicator
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.indicator_iff
assert_kernel_only TetraStereo.Combinatorics.TernaryCover.count_eq
