import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteObstruction

/-! # A uniform prefix defect on the closed set of planar and orthogonal data -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

def charge (A B : Mask) (u : Rays) :=
  ∑ T : Mask, if A ⊆ T ∧ T ⊆ B then |probe u T| else 0

def discrepancy (A B : Mask) (u : Rays) :=
  charge ∅ A u + charge A B u + charge B univ u

theorem charge_ge (A B : Mask) (u : Rays) : 0 ≤ charge A B u :=
  sum_nonneg fun _ _ => by split <;> simp

theorem charge_le (u : Rays) (a : A ⊆ T) (b : T ⊆ B) : |probe u T| ≤ charge A B u := by
  have p : (if A ⊆ T ∧ T ⊆ B then |probe u T| else 0) ≤ charge A B u :=
    single_le_sum (f := fun H => if A ⊆ H ∧ H ⊆ B then |probe u H| else 0)
      (fun H _ => by dsimp only; split <;> simp) (mem_univ _)
  rwa [if_pos ⟨a,b⟩] at p

theorem discrepancy_pos (h : A ⊆ B) (u : Rays)
    (g : Narrow u) (w : ∀ i, inner (u i) (u i) = 1) :
    0 < discrepancy A B u := by
  by_contra! t
  apply obstruction g (A := A) (B := B)
  refine ⟨h,w,fun T e => abs_nonpos_iff.mp ?_⟩
  apply le_trans _ t
  unfold discrepancy
  have a := charge_ge ∅ A u
  have b := charge_ge A B u
  have c := charge_ge B univ u
  rcases e with q|⟨q,r⟩|q
  · exact (charge_le u (empty_subset _) q).trans (by linarith)
  · exact (charge_le u q r).trans (by linarith)
  exact (charge_le u q (subset_univ _)).trans (by linarith)

theorem charge_cont (A B : Mask) : Continuous (fun x : Box => charge A B (Batch.read x)) := by
  apply continuous_finset_sum
  intro T _
  by_cases e : A ⊆ T ∧ T ⊆ B
  · simp only [e]; exact (probe_cont T).abs
  simp only [e,if_false]; exact continuous_const

theorem narrow_closed : IsClosed {x : Box | Narrow (Batch.read x)} := by
  simp only [Narrow,Flat,Grid,Set.setOf_or,Set.setOf_forall]
  apply IsClosed.union
  all_goals
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro k
    apply isClosed_eq _ continuous_const
    simp only [Batch.read,inner,normal]
    fun_prop

assert_kernel_only discrepancy_pos
assert_kernel_only narrow_closed

end
end TetraStereo.Clar.Affinity.Route
