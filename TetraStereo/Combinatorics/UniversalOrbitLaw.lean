import TetraStereo.Combinatorics.UniversalOrbitCounts

/-! # All admissible traces repeat the same seven letters -/
namespace TetraStereo.Combinatorics.Universal.Diamond

variable {m : ℕ} {x : Grid} {s : Bool} {h last : Letters}

theorem chunks (l : Letters) (t : Trace l 14 (0,0,0) false []) (hw : wrap l = true) :
    seventh l = true ∧ pattern l = true := by
  cases t with
  | @step _ _ _ _ i _ rest =>
    cases rest with
    | @step _ _ _ _ j ok tail =>
      have h : i ≠ j := by simpa [legal,ne_comm] using ok
      have hm : l ∈ chunk i j := List.mem_filter.mpr ⟨trace_iff.mp tail,hw⟩
      exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (certificate i j h).1 l hm)

theorem classify (a : ℕ → Fin 4) (ht : Trace (history a 14) 14 (0,0,0) false [])
    (adj : a 13 ≠ a 0) (u : a 11 ≠ a 0) (v : a 12 ≠ a 1) (w : a 13 ≠ a 2) :
    seventh (history a 14) = true ∧ pattern (history a 14) = true := by
  have hw : wrap (history a 14) = true := by
    change (a 13 != a 0 && a 11 != a 0 && a 12 != a 1 && a 13 != a 2) = true
    simp [adj,u,v,w]
  exact chunks _ ht hw

theorem period_seven (a : ℕ → Fin 4) (ht : Trace (history a 14) 14 (0,0,0) false [])
    (adj : a 13 ≠ a 0) (u : a 11 ≠ a 0) (v : a 12 ≠ a 1) (w : a 13 ≠ a 2) :
    ∀ j : Fin 7, a (j.val+7) = a j.val := by
  have h := (classify a ht adj u v w).1
  intro j
  have e (k : Fin 7) : (history a 14)[k.val]? = (history a 14)[k.val+7]? :=
    eq_of_beq (List.all_eq_true.mp h k (List.mem_finRange k))
  fin_cases j
  · exact Option.some.inj (e 6)
  · exact Option.some.inj (e 5)
  · exact Option.some.inj (e 4)
  · exact Option.some.inj (e 3)
  · exact Option.some.inj (e 2)
  · exact Option.some.inj (e 1)
  · exact Option.some.inj (e 0)

assert_kernel_only classify
assert_kernel_only period_seven
end TetraStereo.Combinatorics.Universal.Diamond
