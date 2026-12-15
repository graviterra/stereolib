import TetraStereo.Combinatorics.UniversalContactSampling

/-!
# The reachable upper endpoint of a rational fan

The shared parameter must obey the input limit and every individual
flattening limit. A maximum over a complete list of positive tip
parameters computes their joint upper bound. Repetition is harmless.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime

variable {J : Type}

def capM (xs : List J) (L : ℚ) (k : J → ℚ) : Meter ℚ :=
  ((peakM k xs).localOp (4 - ·)).next fun top =>
    (unitOp (decide (L ≤ top))).localOp fun ok => if ok then L else top

variable (xs : List J) (L : ℚ) (k : J → ℚ)

theorem capM_steps : (capM xs L k).steps = 3*xs.length+5 := by
  simp only [capM,peakM_steps,Meter.localOp,Meter.next,unitOp]

theorem capM_out : (capM xs L k).out = min L (4 - (peakM k xs).out) := by
  simp [capM,Meter.localOp,Meter.next,unitOp,min_def]

theorem peakM_hit (ne : xs ≠ []) (hk : ∀ j, 0 < k j) :
    ∃ j ∈ xs, (peakM k xs).out = k j := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons j xs ih =>
    by_cases h : (peakM k xs).out ≤ k j
    · exact ⟨j,List.mem_cons_self,by simp [peakM,Meter.next,Meter.localOp,unitOp,h]⟩
    have n : xs ≠ [] := by
      rintro rfl
      exact h (hk j).le
    obtain ⟨i,mem,eq⟩ := ih n
    exact ⟨i,List.mem_cons_of_mem _ mem,by
      simp only [peakM,Meter.next,Meter.localOp,unitOp,decide_eq_true_eq,if_neg h]
      exact eq⟩

theorem capM_iff (ne : xs ≠ []) (full : ∀ i, i ∈ xs) (hk : ∀ j, 0 < k j) (s : ℝ) :
    s ≤ ((capM xs L k).out : ℝ) ↔ s ≤ (L:ℝ) ∧ ∀ j, s ≤ 4-(k j:ℝ) := by
  rw [capM_out]
  push_cast
  rw [le_min_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro le j
    have ub := ((peakM_le xs k (peakM k xs).out).mp le_rfl).2 j (full j)
    exact le.trans (sub_le_sub_left (by exact_mod_cast ub) _)
  intro all
  obtain ⟨j,_,eq⟩ := peakM_hit xs k ne hk
  rw [eq]
  exact all j

theorem capM_lt_four (ne : xs ≠ []) (full : ∀ i, i ∈ xs) (hk : ∀ j, 0 < k j) :
    ((capM xs L k).out : ℝ) < 4 := by
  obtain ⟨j,_⟩ := List.exists_mem_of_ne_nil xs ne
  have h := ((capM_iff xs L k ne full hk _).mp le_rfl).2 j
  exact h.trans_lt (sub_lt_self _ (by exact_mod_cast hk j))

assert_kernel_only capM_steps
assert_kernel_only capM_out
assert_kernel_only peakM_hit
assert_kernel_only capM_iff
assert_kernel_only capM_lt_four

end TetraStereo.Combinatorics.Universal.Flip.Fan
