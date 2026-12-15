import TetraStereo.Combinatorics.UniversalContactSimple
import TetraStereo.Combinatorics.UniversalContactRadical

/-!
# Testing the concrete coordinates for vertex injectivity

All poses with a specified marking and base parameter agree on
injectivity. This includes the executable radical representative.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip
variable {J : Type} [Nonempty J] {k : J → ℝ} {b : J → Bool} {s : ℝ}
  {p : Fin 3 ⊕ J → V}

theorem Marks.injective_iff (marks : Marks b p) (fit : AtBase k s p)
    (hs : 0 < s) (hk : ∀ i, 0 < k i) :
    Function.Injective p ↔ DistinctMarks s k b := by
  have model : Model s s k p := ⟨s,⟨le_rfl,le_rfl⟩,fit⟩
  constructor
  · intro inj i j ne eq
    refine ⟨Model.tied_strict fit hs hk inj ne eq,?_⟩
    intro same
    have nonneg := marked_pair (marks i) (marks j)
    simp only [Marked,same,BEq.rfl,↓reduceIte] at nonneg
    exact not_lt.mpr nonneg (model.tied_product hs hk inj ne eq)
  intro d
  apply (model.injective_iff hs hk).mpr
  intro i j ne eq coll
  obtain ⟨strict,diff⟩ := d i j ne eq
  have same := (tied_sign (fit i) (show Fits s (k i) (p ∘ cell j) by rw [eq]; exact fit j)
    hs (hk i)).mp coll
  have nonpos := marked_pair (marks i) (marks j)
  simp only [Marked,beq_iff_eq,diff,↓reduceIte,← same,← sq] at nonpos
  have zero := sq_eq_zero_iff.mp (le_antisymm nonpos (sq_nonneg _))
  exact strict.ne ((fit i).flat_iff hs (hk i) |>.mp zero)

theorem radical_injective_iff (s : ℚ) (k : J → ℚ) (b : J → Bool)
    (hs : (0:ℝ) < s) (ht : (s:ℝ) < 4) (hk : ∀ i, (0:ℝ) < k i)
    (bound : ∀ i, (s:ℝ) ≤ 4-(k i:ℝ)) :
    Function.Injective (radicalPose s k b) ↔ DistinctMarks s (fun i => (k i:ℝ)) b := by
  obtain ⟨fit,marks⟩ := radical_spec s k b hs ht hk bound
  exact marks.injective_iff fit hs hk

assert_kernel_only Marks.injective_iff
assert_kernel_only radical_injective_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
