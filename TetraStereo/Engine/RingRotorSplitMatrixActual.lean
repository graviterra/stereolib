import TetraStereo.Engine.RingRotorSplitMatrixContrast

/-! # One robust decoder for independent observations with the two-sided power density -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


open Power Tent
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {d s : ℕ → ℝ}

theorem normalized {X : Ω → ℝ} {s : ℝ} (hx : Measurable X)
    (hm : μ.map X = P.noise s) : IsProbabilityMeasure P.law := by
  have he := congrArg (fun ν : Measure ℝ => ν univ) hm
  simp only [noise,Measure.map_apply hx MeasurableSet.univ,
    Measure.map_apply (show Measurable (fun p : ℝ × ℝ => p.1+s*p.2) by fun_prop)
      MeasurableSet.univ,preimage_univ,measure_univ] at he
  rw [← univ_prod_univ,Measure.prod_prod,show (gaussianReal 0 1) univ = 1 from measure_univ,mul_one] at he
  exact ⟨he.symm⟩

lemma witness (hj : P.κ = 1 → P.left ≠ P.right) :
    ∃ B D G, Probe B D G ∧ P.layer D 0 0 ≠ 0 := by
  have h (t : ℝ) (ht : 1 ≤ |t|) (he : (∫ x, P.tangent x * diff t x) ≠ 0) :
      ∃ B D G, Probe B D G ∧ P.layer D 0 0 ≠ 0 := by
    have hp := probe ht
    exact ⟨_,_,_,hp,by rw [P.unsmoothed hp.derivative hp.compactD]; exact he⟩
  by_cases hk : P.κ = 1
  · exact h (-1) (by norm_num) (P.jump_contrast hk (hj hk))
  · exact h 2 (by norm_num) (P.power_contrast hk)

/-- A common event for every target and every vanishing relative perturbation.
No symmetry or nonzero smoothing is required. -/
theorem readable (hj : P.κ = 1 → P.left ≠ P.right)
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
    (hd : ∀ n, d n ≠ 0) (hs : ∀ n, 0 ≤ s n)
    (ht : Tendsto d atTop (𝓝 0)) (hu : Tendsto s atTop (𝓝 0))
    (hw : ¬ Summable (fun n => cost P.κ (s n) (d n))) :
    Readable μ X d := by
  haveI := P.normalized (hx 0) (hm 0)
  refine nonlinear P.small.le hd hs ht hu hw hx hi ?_
  intro h hp hh hr
  obtain ⟨B,D,G,probe',hc⟩ := P.witness hj
  refine ⟨fun F hf hF => ⟨_,P.scaled_limit hx hm hp hh hr hf hF⟩,B,D,G,_,probe',hc,?_⟩
  exact P.scaled_limit hx hm hp hh hr probe'.derivative probe'.compactD

assert_kernel_only witness
assert_kernel_only readable
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
