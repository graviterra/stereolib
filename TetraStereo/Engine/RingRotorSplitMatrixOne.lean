import TetraStereo.Engine.RingRotorSplitMatrixProbe

/-! # A single Borel estimator from one probe with nonzero limiting slope -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}

variable {κ : ℝ} {Z : ℕ → Ω → ℝ} {b a : ℕ → ℝ} {B D G : ℝ → ℝ} {c : ℝ}


theorem one (T : Tests μ Z b) (P : Probe B D G) (hc : c ≠ 0)
    (hl : Limit μ Z b D c) (ha : ∀ n, a n ≠ 0) (hu : ∀ n, |a n| ≤ 1)
    (hs : Tendsto a atTop (𝓝 0)) (hd : ¬ Summable (mass a b)) :
    Readable μ Z a := by
  have hw n : 0 < mass a b n := mul_pos (sq_pos_of_ne_zero (ha n)) (T.positive n)
  obtain ⟨_,hb⟩ := T.bound P.test P.compact (v := a) (a := a) (fun _ => le_rfl)
  obtain ⟨p,hp,he⟩ := (hb.vanishes hw hd).exists_seq_tendsto_ae
  obtain ⟨q,hq,hf⟩ := T.event ha hu hd P.derivative P.compactD hl hp.tendsto_atTop
  obtain ⟨g,hg⟩ := T.limits G P.envelope P.compactG
  obtain ⟨k,hk,hi⟩ := T.event ha hu hd P.envelope P.compactG hg (hp.tendsto_atTop.comp hq)
  let r := p ∘ q ∘ k
  have hr : Tendsto r atTop atTop := hp.tendsto_atTop.comp (hq.comp hk)
  let F := fun n (y : ℕ → ℝ) =>
    (total (fun j => a j * B (y j)) (r n) / total (mass a b) (r n)
      - ∫ u, score (test a B Z) (mass a b) (r n) u ∂μ) / c
  have hm n : Measurable (F n) := by
    have hB := P.test.measurable
    unfold F total
    fun_prop
  refine ⟨fun y => limUnder atTop (fun n => F n y),
    (StronglyMeasurable.limUnder (l := atTop) (f := F)
      (fun n => (hm n).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [he,hf,hi] with u h₁ h₂ h₃ y t hy
  have ht := P.remainder (z := fun j => Z j u) hr hw hd ha hs h₃ hy
  have hv := ((ht.add ((h₂.comp hk).const_mul t)).add (h₁.comp (hq.comp hk))).div_const c
  rw [zero_add,add_zero,mul_div_cancel_right₀ _ hc] at hv
  apply Tendsto.limUnder_eq
  refine hv.congr fun n => ?_
  simp only [F,Function.comp_apply,centered,score,total,test,squared,r,sum_sub_distrib,
    ← mul_sum,sub_div]
  ring

assert_kernel_only one
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
