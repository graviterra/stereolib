import TetraStereo.Combinatorics.UniversalCellMotion
import TetraStereo.Combinatorics.UniversalCellAlgebraic
import TetraStereo.Combinatorics.UniversalCellThreshold
import TetraStereo.Combinatorics.UniversalEnergyMinimax

/-!
# The exact energy spectrum of a motion

A quantifier-free formula describes all real ceilings. Its lower
endpoint, when present as a finite infimum, is algebraic whether or
not there is an optimal path. The reported tag distinguishes those
two cases from disconnection at every ceiling.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Energy Set Polynomial

variable {α : Type} [DecidableEq α] (xs : List α)
  (D : Formula α) (p : Potential α) (x y : α → ℚ)

def spectrum : Formula Unit :=
  motion xs (levelFamily D p) (fun i => .rat (x i)) (fun i => .rat (y i)) ()

def pathTest (a : ℚ) := (spectrum xs D p x y).check (fun _ => a)

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem spectrum_iff (a : ℝ) :
    a ∈ ray (spectrum xs D p x y) ↔
      JoinedIn (below D p a) (realPoint x) (realPoint y) := by
  rw [ray,mem_setOf_eq,spectrum,motion_iff _ _ _ _ _ full,Param.level_fibre]
  rfl

theorem spectrum_eq :
    ray (spectrum xs D p x y) = ceilings D p (realPoint x) (realPoint y) :=
  Set.ext (spectrum_iff xs D p x y full)

theorem pathTest_iff (a : ℚ) :
    pathTest xs D p x y a = true ↔
      JoinedIn (below D p a) (realPoint x) (realPoint y) := by
  rw [pathTest,Formula.check_iff]
  exact spectrum_iff xs D p x y full _

theorem spectrum_up : Upward (spectrum xs D p x y) := by
  intro a b h ha
  rw [spectrum_iff xs D p x y full] at ha ⊢
  exact ha.mono (sublevel_mono h)

theorem spectrum_bdd : BddBelow (ray (spectrum xs D p x y)) := by
  rw [spectrum_eq xs D p x y full]
  exact ⟨p.val (realPoint x),fun _ h => (JoinedIn.source_mem h).2⟩

theorem spectrum_cases :
    let H := spectrum xs D p x y
    let S := ceilings D p (realPoint x) (realPoint y)
    let m := barrier D p (realPoint x) (realPoint y)
    (classify H = .unreachable ↔ S = ∅) ∧
    (classify H = .attained ↔ S = Ici m) ∧
    (classify H = .unattained ↔ S = Ioi m) ∧
    (∀ a, a ∈ ray (boundary H) ↔ S.Nonempty ∧ a = m) := by
  have up := spectrum_up xs D p x y full
  have hb := spectrum_bdd xs D p x y full
  simp only [barrier,← spectrum_eq xs D p x y full]
  exact ⟨classify_unreachable_iff _,classify_attained_iff _ up hb,
    classify_unattained_iff _ up hb,boundary_iff _ up hb⟩

theorem spectrum_algebraic (h : (ceilings D p (realPoint x) (realPoint y)).Nonempty) :
    let H := spectrum xs D p x y
    let m := barrier D p (realPoint x) (realPoint y)
    IsAlgebraic ℚ m ∧ cutPolynomial H ≠ 0 ∧
      (cutPolynomial H).natDegree ≤ cutBound () H ∧ aeval m (cutPolynomial H) = 0 := by
  have hb := spectrum_bdd xs D p x y full
  rw [← spectrum_eq xs D p x y full] at h
  simp only [barrier,← spectrum_eq xs D p x y full]
  have hc := cutPolynomial_spec (spectrum xs D p x y)
  exact ⟨algebraic_of_infimum _ h hb,hc.1,hc.2.1,cut_at_infimum _ h hb⟩

assert_kernel_only spectrum_iff
assert_kernel_only spectrum_eq
assert_kernel_only pathTest_iff
assert_kernel_only spectrum_cases
assert_kernel_only spectrum_algebraic
end TetraStereo.Combinatorics.Universal.Cell
