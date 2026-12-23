import TetraStereo.Engine.RingRotorSplitBiasNewRVariation

/-! # Simultaneous bound for all pairs of probes in a plateau -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Mesh

private theorem finite_span (f : ℕ → ℝ) (n : ℕ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |f i-f j| ≤ ∑ k ∈ Finset.range n, |f (k+1)-f k| := by
  have hl (a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
      |f b-f a| ≤ ∑ k ∈ Finset.range n, |f (k+1)-f k| := by
    have he : ∑ k ∈ Finset.Ico a b, (f (k+1)-f k) = f b-f a := by
      rw [Finset.sum_Ico_eq_sub _ ha,Finset.sum_range_sub,Finset.sum_range_sub]
      ring
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hb))
      (fun _ _ _ => abs_nonneg _))
  rcases le_total i j with h|h
  · rw [abs_sub_comm]
    exact hl _ _ h hj
  exact hl _ _ h hi

private theorem touches {x : ℝ} (hx : x ∈ Icc l r) {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∃ i ≤ n+1, node l r n i ∈ U := by
  rcases hx.1.eq_or_lt with h|h
  · exact Eventually.of_forall fun n => ⟨0,Nat.zero_le _,by rw [first,h]; exact mem_of_mem_nhds hu⟩
  rcases hx.2.eq_or_lt with h'|h'
  · exact Eventually.of_forall fun n => ⟨n+1,le_rfl,by rw [last,← h']; exact mem_of_mem_nhds hu⟩
  exact enters (show x ∈ Ioo l r from ⟨h,h'⟩) hu

theorem simultaneous (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (ω : Ω) :
    ENNReal.ofReal ((E.Z s ω-E.Z t ω)^2) ≤ E.budget l r ω := by
  apply (le_liminf_iff).mpr
  intro a ha
  let H (p : ℝ × ℝ) := ENNReal.ofReal ((E.Z p.1 ω-E.Z p.2 ω)^2)
  have hc : Continuous H := ENNReal.continuous_ofReal.comp
    ((((E.Z_continuous ω).comp continuous_fst).sub
      ((E.Z_continuous ω).comp continuous_snd)).pow 2)
  have hv : {p | a < H p} ∈ 𝓝 (s,t) := hc.continuousAt.tendsto (lt_mem_nhds ha)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hv
  filter_upwards [touches hs hU,touches ht hV] with n h₁ h₂
  obtain ⟨i,hi,hu⟩ := h₁
  obtain ⟨j,hj,hv⟩ := h₂
  have hw : a < H (node l r n i,node l r n j) := h ⟨hu,hv⟩
  refine hw.trans_le (ENNReal.ofReal_le_ofReal ?_)
  let f := fun k => E.Z (node l r n k) ω
  exact (sq_abs (f i-f j)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (finite_span f (n+1) hi hj) _)

assert_kernel_only simultaneous
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
