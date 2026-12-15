import TetraStereo.Combinatorics.HexagonBoundary
import TetraStereo.Combinatorics.HexagonRealizeStrict
import TetraStereo.Combinatorics.HexagonStripEight

/-!
# The one-bond cutoff for the arity of geometric constraints

The graph, tetrahedral geometry, recorded signs and allowed ambient motions
are identical on the two sides. Only the exclusion of nonbonded contacts
at one unit changes. The recorded words, not spatial embeddings, are counted.
-/
namespace TetraStereo.Combinatorics.HexagonStrip

/-- Only the interior signs must alternate. Neither end sign is prescribed. -/
theorem strict_iff {L : ℕ} (hL : 5 ≤ L) (w : ℕ → Bool) :
    Beyond L 1 w ↔ ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1) := by
  refine ⟨Beyond.alternates, ?_⟩
  intro ha
  obtain ⟨y,u,t,n,p,h,hw⟩ := strict_plan hL ha
  exact StrictPlan.sufficient hL p h hw

/-- Exactly eight finite sign words survive at every length L ≥ 5. -/
theorem eight_words {L : ℕ} (hL : 5 ≤ L) :
    Nat.card (Recorded L (Beyond L 1)) = 8 :=
  card_of_alternation hL _ (strict_iff hL)

/-- Actual realizations are recovered by joining the two-site projections. -/
theorem pairs_suffice {L : ℕ} (hL : 5 ≤ L) (w : ℕ → Bool) :
    Passes L 2 (Beyond L 1) w ↔ Beyond L 1 w := by
  refine ⟨fun h => (strict_iff hL w).mpr (observable_pairs h), ?_⟩
  exact fun hw _ _ _ => ⟨w,hw,fun _ _ => rfl⟩

/-- One-site tests really are weaker. The constant false word is impossible
but each of its bits has a completion, obtained by alternating from that bit. -/
theorem singles_fail {L : ℕ} (hL : 5 ≤ L) :
    Passes L 1 (Beyond L 1) (fun _ => false) ∧ ¬ Beyond L 1 (fun _ => false) := by
  refine ⟨?_,fun h => (strict_iff hL _).mp h 1 le_rfl (by omega) rfl⟩
  intro S _ hs
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha⟩ := hn
    let v := fun i : ℕ => decide (i%2 ≠ a%2)
    have hv : Beyond L 1 v := by
      apply (strict_iff hL _).mpr
      intro i _ _
      simp only [v,ne_eq,decide_eq_decide]
      omega
    refine ⟨v,hv,?_⟩
    intro i hi
    have he := Finset.card_le_one_iff.mp hs hi ha
    simp [v,he]
  · refine ⟨fun i => decide (i%2=1),?_,fun i hi => (hn ⟨i,hi⟩).elim⟩
    apply (strict_iff hL _).mpr
    intro i _ _
    simp only [ne_eq,decide_eq_decide]
    omega

/-- At equality, the same graph admits an obstruction invisible to every
k-site projection. Excluding equality makes arity two exact and minimal. -/
theorem arity_cutoff (k : ℕ) :
    let L := lengthFor k
    (Passes L k (WithSpacing L) (prescription k) ∧ ¬ WithSpacing L (prescription k)) ∧
    (∀ w, Passes L 2 (Beyond L 1) w ↔ Beyond L 1 w) ∧
    (∃ w, Passes L 1 (Beyond L 1) w ∧ ¬ Beyond L 1 w) ∧
    Nat.card (Recorded L (Beyond L 1)) = 8 := by
  have hL : 5 ≤ lengthFor k := by unfold lengthFor; omega
  exact ⟨unbounded_separated k,pairs_suffice hL,⟨_,singles_fail hL⟩,eight_words hL⟩

assert_kernel_only strict_iff
assert_kernel_only eight_words
assert_kernel_only pairs_suffice
assert_kernel_only singles_fail
assert_kernel_only arity_cutoff

end TetraStereo.Combinatorics.HexagonStrip
