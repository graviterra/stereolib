import TetraStereo.Engine.RingRotorSplitCaptureFitted

/-! # The conditional law of the number of velocity crossings -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open Launch (Bath)
theorem Partition.binomial (H : Partition f b d a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (m : ℕ) :
    Tendsto (fun n => (source (N n)).real {ω |
      ((actual ha (S n) (hn n)).opposite (leftProbes a (L n)) (rightProbes a (L n)) ω).card = m})
      atTop (𝓝 ((k.choose m:ℝ)*(1/2)^k)) := by
  let B := {s : Finset (Fin k) // s.card = m}
  let F n := (actual ha (S n) (hn n)).opposite (leftProbes a (L n)) (rightProbes a (L n))
  have ht := tendsto_finset_sum (Finset.univ : Finset B) fun i _ => H.fair ha hn h hf hN i.val
  simp only [Finset.sum_const,Finset.card_univ,B,Fintype.card_finset_len,
    Fintype.card_fin,nsmul_eq_mul] at ht
  refine ht.congr fun n => ?_
  have hs : {w | (F n w).card = m} = ⋃ i : B, {w | F n w = i.val} := by
    ext w
    simp only [mem_setOf,mem_iUnion]
    exact ⟨fun h => ⟨⟨F n w,h⟩,rfl⟩, fun ⟨r,h⟩ => h.symm ▸ r.property⟩
  have hm : ∀ i : B, MeasurableSet {w | F n w = i.val} := by
    intro i
    let T := actual ha (S n) (hn n)
    have he : {w | F n w = i.val} =
        ⋂ j, {w | (j ∈ F n w ↔ j ∈ i.val)} := by ext w; simp [Finset.ext_iff]
    rw [he]
    refine MeasurableSet.iInter fun j => ?_
    have h₀ : MeasurableSet {w | j ∈ F n w} := by
      simp only [F,ScoreCurve.opposite,Finset.mem_filter,Finset.mem_univ,true_and]
      exact T.disagrees_meas (leftProbes a (L n)) (rightProbes a (L n)) j
    by_cases hj : j ∈ i.val
    · simpa [hj] using h₀
    · simpa [hj,Set.compl_setOf] using h₀.compl
  change (∑ i : B, (source (N n)).real {w | F n w = i.val}) =
    (source (N n)).real {w | (F n w).card = m}
  rw [hs, measureReal_iUnion_fintype]
  · intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj =>
      hij (Subtype.ext ((show F n w = i.val from hi).symm.trans hj))
  · exact hm
assert_kernel_only Partition.binomial
end TetraStereo.Engine.RingSaddle.Vary.Anchor
