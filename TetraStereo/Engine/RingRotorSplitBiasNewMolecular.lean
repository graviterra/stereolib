import TetraStereo.Engine.RingRotorSplitBiasNewAdjust

/-! # Uniform finite-sample TV bound for noisy molecular readings, with no assumed coupling -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

variable {α C L : ℝ} {M N : ℕ} {ν : Measure (Word N)} [IsProbabilityMeasure ν]

theorem molecular_tv (P : Process μ ℱ B) (hα : 0 < α) (hs : 0 < σ)
    (hL : 2 < L) (hM : 0 < M) (hn : M ≤ N) (hC : C*L ≤ M/(2*L))
    (hq : ∀ i, (q i:ℝ) ≤ C) (hδ : δ ∈ Icc (1:ℝ) 2) (hν : Binary ν L δ)
    {E : Set (I → ℝ)} (hE : MeasurableSet E) :
    |(finiteLaw hα L q σ ν).real E -
      ((panelLaw P q σ δ).map Prod.snd).real E| ≤
      4*L^2/M + √(Fintype.card I) * cost α L M / (2*σ) + 4/L^2 := by
  obtain ⟨hu,he,hd,hb⟩ := matched_bounds hδ hL
  have hl := (show (0:ℝ) < 2 by norm_num).trans hL
  have hw := sampled_law P hν hl hu he
  have hh := embedded_tv P hα hs hl hM hn hC hq hδ.1 hd (sampled_meas _ N)
    (hw.symm ▸ hν.clock) (sampled_embedded P _ hl hn) hE
  rw [hw] at hh
  exact hh.trans (add_le_add le_rfl hb)

assert_kernel_only molecular_tv
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
