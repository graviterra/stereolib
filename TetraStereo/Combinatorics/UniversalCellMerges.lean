import TetraStereo.Combinatorics.UniversalCellMergesFormula
import TetraStereo.Combinatorics.UniversalCellMergesCount
import TetraStereo.Combinatorics.UniversalCellEnergy

/-!
# A finite algebraic catalogue for all genuine barriers at once

Fix any monotone family of semialgebraic sets presented by one
rational formula. A strict merger is a height above the admission
levels of both endpoints. Above it they communicate at every level,
below it at no level. The catalogue eliminates both endpoints. They
may have arbitrary real coordinates.
-/
namespace TetraStereo.Combinatorics.Universal.Cell.Merges
open Energy Energy.ComponentCount Energy.Scale Set Polynomial

variable {α : Type} [DecidableEq α] [Fintype α]
  (xs : List α) (f : Formula (α ⊕ Unit)) (full : ∀ i, i ∈ xs)

include full

theorem bothF_iff (x y : α → ℝ) (m : ℝ) :
    (bothF xs f).Holds (pair x y m) ↔ Jump (level f) x y m := by
  simp only [bothF,Formula.Holds,someF_iff [()] (by simp),everyF_iff [()] (by simp),
    earlyF_iff,atF_iff xs f x y m _ full,Jump]
  constructor
  · rintro ⟨⟨s,h⟩,k⟩
    exact ⟨⟨s (),h⟩,fun t => k (fun _ => t)⟩
  rintro ⟨⟨t,h⟩,k⟩
  exact ⟨⟨fun _ => t,h⟩,fun s => k (s ())⟩

theorem catalogue_eq : ray (catalogue xs f) = jumps (level f) := by
  ext m
  rw [ray,mem_setOf_eq,catalogue,someF_iff _ full]
  change (∃ y : α → ℝ, (someF xs (.inr ()) (bothF xs f)).Holds (Sum.elim y (fun _ => m))) ↔ ∃ x y, Jump (level f) x y m
  rw [@exists_comm _ _ (fun x y => Jump (level f) x y m)]
  apply exists_congr
  intro y
  rw [someF_iff _ full]
  change (∃ x, (bothF xs f).Holds (pair x y m)) ↔ _
  simp only [bothF_iff xs f full]

theorem catalogue_finite (mono : Monotone (level f)) :
    let J := jumps (level f)
    let F := catalogue xs f
    J.Finite ∧ J.ncard ≤ cutBound () F ∧ cutPolynomial F ≠ 0 ∧
      (cutPolynomial F).natDegree ≤ cutBound () F ∧
      ∀ m ∈ J, aeval m (cutPolynomial F) = 0 ∧ IsAlgebraic ℚ m := by
  have hc := jumps_countable (level f) mono (fun t =>
    (finite_paths xs f full (fun _ => t)).1)
  have eq (m : ℝ) (_ : m ∈ (univ : Set ℝ)) :
      m ∈ jumps (level f) ↔
        (catalogue xs f).Holds (Function.update (fun _ => 0) () m) := by
    have e : Function.update (fun _ : Unit => (0:ℝ)) () m = fun _ => m := by
      funext j; cases j; simp
    rw [e,← catalogue_eq xs f full]
    rfl
  have bound := countable_slice_bound () (fun _ => 0) hc isOpen_univ (catalogue xs f) eq
  rw [inter_univ] at bound
  have poly := cutPolynomial_spec (catalogue xs f)
  refine ⟨bound.1,bound.2,poly.1,poly.2.1,fun m hm => ?_⟩
  have root := (cutPolynomial_aeval (catalogue xs f) m).mpr
    (countable_slice_subset () (fun _ => 0) hc isOpen_univ (catalogue xs f) eq ⟨hm,trivial⟩)
  exact ⟨root,_,poly.1,root⟩

assert_kernel_only bothF_iff
assert_kernel_only catalogue_eq
assert_kernel_only catalogue_finite
end TetraStereo.Combinatorics.Universal.Cell.Merges
