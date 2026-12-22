import TetraStereo.Engine.RingRotorSplitArcLabel

/-! # Factorization for any finite sequence of consecutive blocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc

def lengthBefore (n : ℕ → ℕ) (j : ℕ) := ∑ i ∈ Finset.range j, n i

lemma length_succ (n : ℕ → ℕ) (j : ℕ) :
    lengthBefore n (j+1) = lengthBefore n j + n j := Finset.sum_range_succ n j

def outcome (n k : ℕ → ℕ) (l : ℕ) :=
  {w | ∀ j < l, (ones (label (lengthBefore n j) (n j) w)).card = k j}

lemma past {n k : ℕ → ℕ} {l : ℕ} :
    ∃ A : Set (Fin (lengthBefore n l) → Bool), outcome n k l =
      label 0 (lengthBefore n l) ⁻¹' A := by
  refine ⟨label 0 (lengthBefore n l) '' outcome n k l,?_⟩
  apply Set.Subset.antisymm (Set.subset_preimage_image _ _)
  rintro w ⟨v,hv,he⟩ j hj
  have hm : lengthBefore n j + n j ≤ lengthBefore n l := by
    rw [← length_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  have he' : label (lengthBefore n j) (n j) v = label (lengthBefore n j) (n j) w := by
    funext i
    simpa only [label,zero_add] using congrFun he
      ⟨lengthBefore n j+i.val,by omega⟩
  rw [← he']
  exact hv j hj

theorem outcome_meas (n k : ℕ → ℕ) (l : ℕ) : MeasurableSet (outcome n k l) := by
  obtain ⟨A,hA⟩ := past (n := n) (k := k) (l := l)
  rw [hA]
  exact label_meas _ (Set.to_countable _).measurableSet

lemma step_prob (n k : ℕ → ℕ) (l : ℕ) :
    noiseLaw.real (outcome n k (l+1)) =
      noiseLaw.real (outcome n k l) * ((n l).choose (k l) * (1/2)^(n l)) := by
  let B := {b : Fin (n l) → Bool | (ones b).card = k l}
  obtain ⟨A,hA⟩ := past (n := n) (k := k) (l := l)
  have ha := (Set.to_countable A).measurableSet
  have hb := (Set.to_countable B).measurableSet
  have he : outcome n k (l+1) = splitLabel (lengthBefore n l) (n l) ⁻¹' (A ×ˢ B) := by
    ext w
    change (∀ j < l+1, _) ↔ w ∈ label 0 (lengthBefore n l) ⁻¹' A ∧ _
    rw [← hA,Nat.forall_lt_succ_right]
    rfl
  have hf : label 0 (n l) ⁻¹' B = {w | number (n l) w = k l} := by
    ext w
    simp only [B,mem_preimage,mem_setOf_eq,label_prefix,number]
  haveI := Measure.isProbabilityMeasure_map (μ := noiseLaw) (label_meas (lengthBefore n l)).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := noiseLaw) (label_meas (n l)).aemeasurable
  rw [he,← map_measureReal_apply (split_meas _ _) (ha.prod hb),split_law,
    measureReal_prod_prod,map_measureReal_apply (label_meas _) ha,
    map_measureReal_apply (label_meas _) hb,← hA,hf,count_prob]

theorem blocks (n k : ℕ → ℕ) (l : ℕ) : noiseLaw.real (outcome n k l) =
    ∏ i ∈ Finset.range l, ((n i).choose (k i) * (1/2)^(n i) : ℝ) := by
  induction l with
  | zero => simp [outcome]
  | succ l ih => rw [step_prob,ih, Finset.prod_range_succ]

assert_kernel_only blocks
end TetraStereo.Engine.RingSaddle.Spectral.Arc
