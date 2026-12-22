import TetraStereo.Replication.Wins

/-!
# One parity is missing even if there is no actual first win

In the relaxed system, concatenating two different contacts gives a
strict win. A shortest relaxed winner cannot share a parity with any
old contact. No new win in the original system is assumed.
-/
noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ} {v : I → J → ℝ}

def joinWords (u w : Word J N) : Word J (N+N) := by
  let a := fun j => u.val j + w.val j
  have e : cost a = cost u.val + cost w.val := by simp [cost, a, sum_add_distrib]
  exact ⟨a, by have hu := u.property; have hw := w.property; omega⟩

lemma join_win {u w : Word J N} {i : I} {t : ℝ}
    (left : t ≤ avg v i u) (right : t < avg v i w) :
    t < avg v i (joinWords u w) := by
  have a := (le_div_iff₀ (pos_cost u)).mp left
  have d := (lt_div_iff₀ (pos_cost w)).mp right
  have h := add_lt_add_of_le_of_lt a d
  have costEq : cost (joinWords u w).val = cost u.val + cost w.val := by
    simp [joinWords, cost, sum_add_distrib]
  have totEq : total (v i) (joinWords u w).val = total (v i) u.val + total (v i) w.val := by
    simp [joinWords, total, Nat.cast_add, add_mul, sum_add_distrib]
  apply (lt_div_iff₀ (pos_cost (joinWords u w))).mpr
  rw [costEq, Nat.cast_add, mul_add, totEq]
  exact h

lemma relaxed_win [Nontrivial I] {b : I → ℝ} {w : I → Word J N}
    (tight : ∀ i, Contact (avg v) b i (w i)) :
    ∃ a : Word J (N+N), ∀ i, b i < avg v i a := by
  obtain ⟨i, j, ne⟩ := exists_pair_ne I
  refine ⟨joinWords (w i) (w j), fun k => ?_⟩
  by_cases kj : k = j
  · subst k
    have e : joinWords (w i) (w j) = joinWords (w j) (w i) := by
      apply Subtype.ext
      funext t
      exact Nat.add_comm _ _
    rw [e]
    exact join_win (contact_le (tight j)) ((tight i).2 j ne.symm)
  · exact join_win (contact_le (tight i)) ((tight j).2 k kj)

/-- The shortest strict win of the relaxed system contributes a missing
parity, whether or not the original strict system is feasible. -/
theorem missing_parity [Nontrivial I] {b : I → ℝ} {w : I → Word J N}
    (no : ∀ u : Word J N, ¬∀ i, b i < avg v i u)
    (tight : ∀ i, Contact (avg v) b i (w i)) :
    ∃ p : Finset J, p ≠ ∅ ∧ ∀ i, oddSet (w i).val ≠ p := by
  classical
  let S := univ.filter fun a : Word J (N+N) => ∀ i, b i < avg v i a
  obtain ⟨a, ha⟩ := relaxed_win tight
  obtain ⟨x, hx, best⟩ := exists_min_image S (fun u => cost u.val)
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have win := (mem_filter.mp hx).2
  have more : N < cost x.val := by
    apply lt_of_not_ge
    intro le
    exact no ⟨x.val, x.property.1, le⟩ win
  refine ⟨oddSet x.val, ?_, ?_⟩
  · intro even
    obtain ⟨z, lt, same⟩ := halve (I := I) even
    exact lt.not_ge (best z (mem_filter.mpr ⟨mem_univ _, fun i =>
      (win i).trans_eq (same v i).symm⟩))
  · intro i he
    let u : Word J (N+N) := ⟨(w i).val, (w i).property.1,
      (w i).property.2.trans (Nat.le_add_right _ _)⟩
    obtain ⟨z, hz⟩ := midpoint_exists (u := u) (w := x) he
    have hu : cost u.val ≤ N := (w i).property.2
    have hc := double_cost hz
    have lt : cost z.val < cost x.val := by omega
    apply lt.not_ge
    refine best z (mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩)
    exact midpoint_win hz (contact_le (tight i)) (win j)

/-- For two or more rivals the global parity upper bound improves by one. -/
theorem strict_parity [Fintype I] [Nontrivial I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I + 1 ≤ 2 ^ Fintype.card J - 1 := by
  classical
  obtain ⟨b, _, no, havew⟩ := contacts h
  choose w hw ne using fun i => odd_contact (havew i)
  obtain ⟨p, he, disj⟩ := missing_parity no hw
  have one : ({p} : Finset (Finset J)).card = 1 := card_singleton _
  have res := count_disjoint (s := {p}) (contact_inj no hw) ne
    (by simpa only [mem_singleton] using Ne.symm he)
    (fun i => by simpa only [mem_singleton] using disj i)
  rw [one] at res
  exact res

#print axioms missing_parity
#print axioms strict_parity

end Replication.FiniteBudget
