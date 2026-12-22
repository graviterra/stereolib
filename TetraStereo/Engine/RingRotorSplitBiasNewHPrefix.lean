import TetraStereo.Engine.RingRotorSplitBiasNewHSharp

/-! # All finite observations have equivalent translated laws -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

open Power Affinity


namespace Cusp
variable (P : Cusp) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ι : Type} [Fintype ι] {X : ι → Ω → ℝ} {s : ι → ℝ}

private theorem tilt_ac {Y : Type*} [MeasurableSpace Y] {p q : Measure Y}
    [IsProbabilityMeasure q] {r : Y → ℝ} (h : Tilt p q r) : q ≪ p := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA ha
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [h.law A hA,Measure.restrict_eq_zero.mpr ha,integral_zero_measure]

theorem finite_records (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n)) (a b : ι → ℝ) :
    let A := μ.map (fun ω n => X n ω + a n)
    let B := μ.map (fun ω n => X n ω + b n)
    A ≪ B ∧ B ≪ A := by
  dsimp only
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hab : a = b := Subsingleton.elim _ _
    rw [hab]
    exact ⟨Measure.AbsolutelyContinuous.rfl,Measure.AbsolutelyContinuous.rfl⟩
  | inr he =>
    obtain ⟨i⟩ := he
    haveI := P.normalized (hx i) (hm i)
    let p := fun (d : ι → ℝ) n => (P.noise (s n)).map (fun x => d n+x)
    haveI (z : ℝ) : IsProbabilityMeasure (P.noise z) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    haveI (d : ι → ℝ) (n : ι) : IsProbabilityMeasure (p d n) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have hd (d : ι → ℝ) (n : ι) : Density volume (p d n) (fun x => P.pdf (s n) (x-d n)) :=
      P.density _ _
    have hu (d : ι → ℝ) : μ.map (fun ω n => X n ω+d n) = Measure.pi (p d) := by
      have h := hi.comp (fun n (z : ℝ) => d n + z) (fun _ => by fun_prop)
      have h₁ := (iIndepFun_iff_map_fun_eq_pi_map
        (fun n => (measurable_const.add (hx n)).aemeasurable)).mp h
      have h₂ (n) : μ.map ((fun z => d n+z) ∘ X n) = p d n := by
        rw [← Measure.map_map (by fun_prop) (hx n),hm n]
      have h₃ (n) : μ.map (fun w => X n w + d n) = p d n := by
        convert h₂ n using 2
        ext w
        exact add_comm _ _
      simp only [add_comm] at h₁
      simpa only [h₃] using h₁
    rw [hu a,hu b]
    exact ⟨tilt_ac (tensor (fun n => (hd b n).tilt (hd a n))),
      tilt_ac (tensor (fun n => (hd a n).tilt (hd b n)))⟩

assert_kernel_only finite_records
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
