import TetraStereo.Combinatorics.UniversalBinaryRadiusTouch
import TetraStereo.Combinatorics.UniversalBinaryMixed

/-!
# Exact arbitrary-star criterion, including boundary attainment

Open balls use a norm inequality only. For closed balls at equality,
one must also test whether the forced displacements expose a dependence
on one open side. Neither result requires an initial angle condition.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip
open Packing
open scoped InnerProductSpace
namespace Radius
noncomputable section
variable {I : Type} [Fintype I] {G : Net I} {p q : I → V} {i : I} {w : I → ℝ} {r : ℝ}

private theorem Sparse.fails (h : Sparse G i w) {u : I → V} {d : V}
    (link : ∀ j, w j ≠ 0 → q j-q i = u j) (dep : (∑ j, w j • u j) = 0)
    (ht : ∀ j, w j ≠ 0 → ⟪d,u j⟫_ℝ < 0) : ¬ G.FreeStars q := by
  intro ok
  obtain ⟨j,hj⟩ := h.2.2.1
  apply hj.ne'
  apply ok i d w _ _ j
  · exact fun k n => ⟨h.2.1 _ n, by rw [link _ n]; exact ht _ n⟩
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) dep
  by_cases n : w k = 0
  · simp [n]
  rw [link _ n]

theorem Sparse.inside (h : Sparse G i w) (lt : ‖offset p i w‖ < r) :
    ∃ q : I → V, (∀ j, ‖q j-p j‖ < r) ∧ ¬ G.FreeStars q := by
  classical
  let t := offset p i w
  let c := aim (∑ j, w j) t
  let v (j : I) := (p j - aim (w j) t) - (p i+c)
  have dep : (∑ j, w j • v j) = 0 := h.translate p (aim_smul _ _)
  obtain ⟨s,size,hits⟩ := h.1
  obtain ⟨u,d,m,b,l⟩ := mixed_dense size hits h.2.2.1 h.2.2.2 dep (sub_pos.mpr lt)
  let q (j : I) := if j = i then p i+c else p i+c + u j
  have pivot : q i = p i+c := if_pos rfl
  refine ⟨q,fun j => ?_,h.fails ?_ b l⟩
  · by_cases ne : j = i
    · subst j
      rw [pivot,add_sub_cancel_left,show ‖c‖ = ‖t‖ from aim_norm ..]
      exact lt
    have eq : q j - p j = (u j-v j)-aim (w j) t := by
      simp only [q,if_neg ne,v]
      abel
    rw [eq]
    apply (norm_sub_le _ _).trans_lt
    rw [aim_norm]
    exact (lt_sub_iff_add_lt.mp (m j))
  intro j nz
  have ne : j ≠ i := fun e => nz (e ▸ h.center)
  rw [pivot,show q j = p i+c+u j from if_neg ne,add_sub_cancel_left]

theorem Sparse.boundary (h : Sparse G i w) (hi : ‖offset p i w‖ ≤ r)
    (showing : side p i w r) :
    ∃ q : I → V, (∀ j, ‖q j-p j‖ ≤ r) ∧ ¬ G.FreeStars q := by
  classical
  obtain ⟨c,d,dist,eq,ht⟩ := showing
  let q (j : I) := if j = i then p i+c else p j - aim (w j) (offset p i w)
  have pivot : q i = p i+c := if_pos rfl
  refine ⟨q,fun j => ?_,h.fails ?_ (h.translate p eq) ht⟩
  · by_cases ne : j = i
    · subst j
      rwa [pivot,add_sub_cancel_left]
    rw [show q j = p j - aim (w j) (offset p i w) from if_neg ne,
      sub_right_comm,sub_self,zero_sub,norm_neg,aim_norm]
    exact hi
  intro j nz
  have ne : j ≠ i := fun e => nz (e ▸ h.center)
  rw [pivot,show q j = p j - aim (w j) (offset p i w) from if_neg ne]

theorem open_iff :
    Margin G p r ↔ ∀ q : I → V, (∀ j, ‖q j-p j‖ < r) → G.FreeStars q := by
  refine ⟨fun h _ => h.free_open,fun all i w s => le_of_not_gt fun lt => ?_⟩
  obtain ⟨q,m,b⟩ := s.inside lt
  exact b (all q m)

theorem closed_iff :
    Safe G p r ↔ ∀ q : I → V, (∀ j, ‖q j-p j‖ ≤ r) → G.FreeStars q := by
  refine ⟨fun h _ => h.free,fun all i w s => ⟨?_,?_⟩⟩
  · exact open_iff.mpr (fun q m => all q (fun j => (m j).le)) i w s
  intro eq a
  obtain ⟨q,m,b⟩ := s.boundary eq.ge a
  exact b (all q m)

assert_kernel_only open_iff
assert_kernel_only closed_iff
end
end Radius
end TetraStereo.Combinatorics.Universal.Binary
