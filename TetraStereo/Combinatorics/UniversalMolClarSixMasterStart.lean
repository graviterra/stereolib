import TetraStereo.Combinatorics.UniversalMolClarSixMasterDense

/-! # Generic starting sets and the flexible degree budget
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {m n : ℕ} {S T : Finset ℂ}

theorem insert_above {z : ℂ} (a : 0 < z.im) (h : Above S) : Above (insert z S) := by
  intro w b
  rcases mem_insert.mp b with rfl|e
  · exact a
  exact h _ e

theorem start (m : ℕ) : ∃ S : Finset ℂ, S.card = m ∧ Above S ∧ Generic S := by
  induction m with
  | zero =>
    refine ⟨∅,rfl,by simp [Above],?_,?_⟩
    · rintro ⟨i,_⟩
      exact (notMem_empty _ i.property).elim
    simpa using empty_indep
  | succ m ih =>
    obtain ⟨S,p,q,g⟩ := ih
    obtain ⟨z,_,u,v,w⟩ := extend_upper g 0 rfl (by norm_num : (0:ℝ)<1)
    exact ⟨insert z S,by rw [card_insert_of_notMem v,p],insert_above u q,w⟩

theorem Generic.flexible (g : Generic S) (b : 2*m ≤ S.card+2)
    (p : RealSection m S) : Flexible m S := by
  intro k T u e
  by_cases y : S.card ≤ T.card
  · obtain rfl := eq_of_subset_of_card_le u y
    exact down p (by omega)
  exact (g.restrict u).separate (by omega)

theorem Generic.full (g : Generic S) (b : 2*m ≤ S.card+1) : Flexible m S :=
  g.flexible (by omega) (g.separate b)

assert_kernel_only start
assert_kernel_only Generic.full
end
end TetraStereo.Clar.Six.Master
