import TetraStereo.Replication.GraphOrder

/-!
# Path totals for uniform edge weights

Appending a vertex to an initial segment adds one singleton path and
q extensions of every path already counted. The total therefore changes
from S to (q + 1) S + 1, independently of the order.
-/
namespace Replication.GraphMargin
open Finset

/-- Every injective ordering gives the same geometric sum, including
the empty graph and the case of zero edge weight. -/
theorem uniform_sum {I : Type*} [Fintype I] (H : Graph I) (q : ℕ)
    (base : ∀ i j, i ≠ j → H.q i j = q) (f : I → ℕ) (hf : Function.Injective f) :
    (∑ i, paths H f i) = ∑ k ∈ range (Fintype.card I), (q+1)^k := by
  classical
  have total (s : Finset I) (down : ∀ i ∈ s, ∀ j, f j < f i → j ∈ s) :
      (∑ i ∈ s, paths H f i) = ∑ k ∈ range s.card, (q+1)^k := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨i,hi,top⟩ := exists_max_image s f hs
      have before (j : I) : j ∈ s.erase i ↔ f j < f i := by
        rw [mem_erase]
        exact ⟨fun ⟨ne,hj⟩ => lt_of_le_of_ne (top j hj) (hf.ne ne),
          fun lt => ⟨fun e => lt.ne (congrArg f e), down i hi j lt⟩⟩
      have prev := ih (s.erase i) (erase_ssubset hi) fun j hj k hk =>
        (before k).mpr (hk.trans ((before j).mp hj))
      have last : paths H f i = 1 + q * ∑ j ∈ s.erase i, paths H f j := by
        have eq : s.erase i = univ.filter fun j => f j < f i := by
          ext j
          simp only [before, mem_filter, mem_univ, true_and]
        rw [paths, mul_sum, eq, sum_filter]
        apply congrArg (1 + ·)
        apply sum_congr rfl
        intro j _
        by_cases h : f j < f i
        · rw [dif_pos h, if_pos h, base i j (fun e => h.ne (congrArg f e.symm))]
        · rw [dif_neg h, if_neg h]
      rw [← sum_erase_add _ _ hi, last, prev, ← card_erase_add_one hi, sum_range_succ']
      simp only [pow_succ, pow_zero, ← sum_mul]
      ring
  simpa using total univ (fun _ _ _ _ => mem_univ _)

#print axioms uniform_sum
end Replication.GraphMargin
