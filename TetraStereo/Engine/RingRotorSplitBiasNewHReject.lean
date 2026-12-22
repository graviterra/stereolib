import TetraStereo.Engine.RingRotorSplitMatrixFull
import TetraStereo.Engine.RingRotorSplitAffinityDichotomy
import Mathlib.Probability.Independence.InfinitePi

/-! # A summable sequence of shift deficits forces finite recovery cost -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

open Power Affinity


namespace Cusp
variable (P : Cusp) [IsProbabilityMeasure P.law]

theorem scalar_summable (hj : P.κ = 1 → P.left ≠ P.right)
    {s t : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0:ℝ) 1)
    {f g : ℕ → ℝ → ℝ}
    (hd : ∀ n, Density volume (P.noise (s n)) (f n))
    (he : ∀ n, Density volume ((P.noise (s n)).map (fun x => t n + x)) (g n))
    (hh : Summable (fun n => 1 - overlap volume (f n) (g n))) :
    Summable (fun n => cost P.κ (s n) (t n)) := by
  let p := fun n => P.noise (s n)
  let q := fun n => (p n).map (fun x => t n+x)
  haveI hp (n : ℕ) : IsProbabilityMeasure (p n) := by
    unfold p noise
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  haveI hq (n : ℕ) : IsProbabilityMeasure (q n) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let μ := Measure.infinitePi p
  have ha : Measure.infinitePi q ≪ μ :=
    ((dichotomy (p := p) (q := q) hd he).1 hh).2
  by_contra hn
  let X := fun (n : ℕ) (w : ℕ → ℝ) => w n
  have hi : iIndepFun X μ :=
    iIndepFun_infinitePi (P := p) (X := fun _ => id) (fun _ => measurable_id)
  obtain ⟨i,_,hi₀,D,hD,h⟩ := P.full hj (X := X) (s := s) (d := t)
    (fun n => measurable_pi_apply _) hi (fun n => Measure.infinitePi_map_eval p n)
    hn (fun n => (hs n).1) (fun n => (hs n).2)
  have h₀ : ∀ᵐ w ∂μ, D (w ∘ i) = 0 := by
    filter_upwards [h] with w hw
    apply hw
    simpa only [Function.comp_def,X,sub_self,zero_div] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  let F := fun (w : ℕ → ℝ) n => t n+w n
  have hf : μ.map F = Measure.infinitePi q :=
    Measure.infinitePi_map_pi p (f := fun n x => t n+x) (by fun_prop)
  have hq₀ : ∀ᵐ w ∂μ.map F, D (w ∘ i) = 0 := hf.symm ▸ ha.ae_le h₀
  have hF : Measurable F := measurable_pi_lambda _ fun n =>
    measurable_const.add (measurable_pi_apply n)
  obtain ⟨w,hw,hh'⟩ := (h.and (ae_of_ae_map hF.aemeasurable hq₀)).exists
  have hue : D (F w ∘ i) = 1 := by
    apply hw
    refine tendsto_const_nhds.congr fun n => ?_
    change 1 = (t (i n)+w (i n)-w (i n))/t (i n)
    rw [add_sub_cancel_right,div_self (hi₀ n)]
  exact zero_ne_one (hh'.symm.trans hue)

assert_kernel_only scalar_summable
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
