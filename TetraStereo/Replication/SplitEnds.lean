import TetraStereo.Replication.GraphOrder

/-!
# Placing a changed edge at the ends of an order

An increasing path using the edge from the first vertex to the last
consists of that edge alone. Its weight therefore contributes exactly
once to the total.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

private theorem ends_rank (a b : I) (ne : a ≠ b) :
    ∃ f : I → ℕ, Function.Injective f ∧ (∀ i, f a ≤ f i) ∧ (∀ i, f i ≤ f b) := by
  classical
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let f := fun i => (if i = a then 0 else if i = b then 2*n else n) + (e i).val
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Fin.ext
    have hi : (e i).val < n := (e i).isLt
    have hj : (e j).val < n := (e j).isLt
    unfold f at h
    split_ifs at h <;> omega
  · intro i
    by_cases h : i = a
    · exact (congrArg f h.symm).le
    have ha : (e a).val < n := (e a).isLt
    simp only [f, if_true, if_neg h]
    split <;> omega
  · intro i
    by_cases h : i = b
    · exact (congrArg f h).le
    have hi : (e i).val < n := (e i).isLt
    simp only [f, if_neg ne.symm, if_true, if_neg h]
    split <;> omega

/-- There is an injective order realizing just the direct increase in
edge weight, with no contribution from longer paths through the edge. -/
theorem ends_order (G H : Graph I) (a b : I) (z : ℕ) (ne : a ≠ b)
    (up : G.q b a = H.q b a + z)
    (same : ∀ i j, ¬(i = b ∧ j = a) → ¬(i = a ∧ j = b) → G.q i j = H.q i j) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, paths G f i) = (∑ i, paths H f i) + z := by
  classical
  obtain ⟨f, hf, low, high⟩ := ends_rank a b ne
  have ab := lt_of_le_of_ne (low b) (hf.ne ne)
  have first : paths H f a = 1 := by
    rw [paths, add_eq_left]
    exact sum_eq_zero fun j _ => dif_neg (low j).not_gt
  have count (i : I) : paths G f i = paths H f i + if i = b then z else 0 := by
    induction i using (measure f).wf.induction with
    | h i ih =>
      have term (j : I) :
          (if _h : f j < f i then G.q i j * paths G f j else 0) =
          (if _h : f j < f i then H.q i j * paths H f j else 0) +
            if j = a then (if i = b then z else 0) else 0 := by
        by_cases edge : i = b ∧ j = a
        · obtain ⟨ib, ja⟩ := edge
          subst i
          subst j
          simp [ab, ih a ab, ne, first, up]
        have zero : (if j = a then (if i = b then z else 0) else 0) = 0 := by
          by_cases ja : j = a
          · rw [if_pos ja, if_neg (fun ib => edge ⟨ib, ja⟩)]
          · rw [if_neg ja]
        rw [zero, add_zero]
        by_cases lt : f j < f i
        · have jb : j ≠ b := fun h => (high i).not_gt (h ▸ lt)
          rw [dif_pos lt, dif_pos lt, same i j edge (fun h => jb h.2),
            ih j lt, if_neg jb, add_zero]
        · rw [dif_neg lt, dif_neg lt]
      conv_lhs => rw [paths]
      conv_rhs => rw [paths]
      simp only [term, sum_add_distrib, add_assoc]
      simp
  exact ⟨f, hf, by simp [count, sum_add_distrib]⟩

#print axioms ends_order
end Replication.GraphMargin
