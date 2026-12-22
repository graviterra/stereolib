import TetraStereo.Engine.RingRotorSplitWienerMoments

/-!
# The terminal mark is independent of the first range time
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

def Balanced (μ : Measure Ω) (B : ℝ → Ω → ℝ) (c : ℝ) (E : Set Ω) :=
  μ.real (E ∩ finishUp B c) = μ.real (E ∩ (finishUp B c)ᶜ)

omit m in
theorem up_orientation : finishUp B c = {ω | orientation B c ω = 1} := by
  ext ω
  simp only [finishUp,orientation,mem_setOf_eq]
  constructor <;> intro h <;> linarith

theorem Process.half (H : Process μ ℱ B) (hc : 0 < c) :
    μ.real (finishUp B c) = 1/2 ∧ μ.real (finishUp B c)ᶜ = 1/2 := by
  have h : μ.real (finishUp B c) = 1/2 := by
    rw [up_orientation]
    exact H.fair_endpoint hc (.inr rfl)
  exact ⟨h,by rw [measureReal_compl (H.up_meas _),probReal_univ,h]; norm_num⟩

theorem Process.split_law (H : Process μ ℱ B) (hc : 0 < c) :
    (μ.restrict (finishUp B c)).map (time B c) =
      (μ.restrict (finishUp B c)ᶜ).map (time B c) := by
  let X (ω : Ω) := exp (-(time B c ω))
  have hm : Measurable X := (H.time_meas _).neg.exp
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1 := H.path.mono fun ω h =>
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (h.hit_nonneg _))⟩
  have hp (n : ℕ) : (∫ ω in finishUp B c, X ω ^ n ∂μ) =
      ∫ ω in (finishUp B c)ᶜ, X ω ^ n ∂μ := by
    by_cases h : n = 0
    · simp [h ,(H.half hc).1,(H.half hc).2]
    have h' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have he : (fun ω => X ω ^ n) = discount B (√(2*n)) c := by
      funext ω
      unfold X discount
      rw [← exp_nat_mul,sq_sqrt (by positivity)]
      congr 1
      ring
    rw [he]
    exact (H.split_transform hc (by positivity)).1
  have he := congrArg (Measure.map (fun x : ℝ => -log x)) (compact_moments hm hb hp)
  simpa only [Measure.map_map (show Measurable (fun x : ℝ => -log x) by fun_prop) hm,
    Function.comp_def,X,log_exp,neg_neg] using he

theorem Process.time_balanced (H : Process μ ℱ B) (hc : 0 < c) (u : ℝ) :
    Balanced μ B c {ω | u < time B c ω} := by
  have he := congrArg (fun ν : Measure ℝ => ν (Ioi u)) (H.split_law hc)
  dsimp only at he
  rw [Measure.map_apply (H.time_meas _) measurableSet_Ioi,
    Measure.map_apply (H.time_meas _) measurableSet_Ioi,
    Measure.restrict_apply (H.time_meas _ measurableSet_Ioi),
    Measure.restrict_apply (H.time_meas _ measurableSet_Ioi)] at he
  exact congrArg ENNReal.toReal he

assert_kernel_only Process.split_law
end TetraStereo.Engine.RingSaddle.Wiener
