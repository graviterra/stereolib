import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.Data.Finset.Sort

/-!
# Strictly ordering finite placements by height

To separate a new displacement v, perturb the current direction by t v.
Every old displacement excludes at most one parameter. Sorting by the
resulting projection gives a common order for all neighborhoods.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

theorem avoid_normals (s : Finset V) : ∃ d : V, ∀ u ∈ s, u ≠ 0 → ⟪d,u⟫_ℝ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v s _ ih =>
    obtain ⟨d,h⟩ := ih
    let bad (u : V) := -⟪d,u⟫_ℝ / ⟪v,u⟫_ℝ
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((insert v s).image bad)
    refine ⟨d+t • v,?_⟩
    intro u hu ne eq
    rw [inner_add_left,real_inner_smul_left] at eq
    by_cases e : ⟪v,u⟫_ℝ = 0
    · rw [e,mul_zero,add_zero] at eq
      rcases Finset.mem_insert.mp hu with a|a
      · subst u
        rw [real_inner_self_eq_norm_sq] at e
        exact (pow_ne_zero _ (norm_ne_zero_iff.mpr ne)) e
      exact h u a ne eq
    apply ht
    exact Finset.mem_image.mpr ⟨u,hu,(div_eq_iff e).mpr (by linarith only [eq])⟩

variable {I : Type} [Fintype I] {p : I → V}

theorem height_injective (h : Function.Injective p) :
    ∃ d : V, Function.Injective (fun i => ⟪d,p i⟫_ℝ) := by
  classical
  let f (ij : I × I) := p ij.1 - p ij.2
  obtain ⟨d,hd⟩ := avoid_normals (Finset.univ.image f)
  refine ⟨d,?_⟩
  intro i j eq
  by_contra ne
  exact hd (p i-p j) (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
    (sub_ne_zero.mpr (h.ne ne)) (by rw [inner_sub_right];exact sub_eq_zero.mpr eq)

theorem height_order (h : Function.Injective p) :
    ∃ (d : V) (xs : List I), xs.Nodup ∧ (∀ i, i ∈ xs) ∧
      xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ) := by
  obtain ⟨d,hd⟩ := height_injective h
  letI : LinearOrder I := LinearOrder.lift' (fun i => ⟪d,p i⟫_ℝ) hd
  let s : Finset I := Finset.univ
  exact ⟨d,s.sort (· ≥ ·),s.sort_nodup _,fun i => (s.mem_sort _).mpr (Finset.mem_univ i),
    s.sortedGT_sort.pairwise⟩

assert_kernel_only avoid_normals
assert_kernel_only height_injective
assert_kernel_only height_order
end TetraStereo.Combinatorics.Universal.Packing
