import TetraStereo.Engine.RingRotorSplitBiasNewHPrefix

/-! # Finite-sample independent kick laws and a testing inequality -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) [IsProbabilityMeasure P.law] {ι : Type} [Fintype ι]

def marginal (s v : ℝ) := (P.noise s).map (fun x => v+x)
def panel (s b : ι → ℝ) (t : ℝ) := Measure.pi (fun i => P.marginal (s i) (b i*t))
def energy (s b : ι → ℝ) (t : ℝ) := ∑ i, cost P.κ (s i) (b i*t)

instance marginal_prob (s v : ℝ) : IsProbabilityMeasure (P.marginal s v) := by
  haveI : IsProbabilityMeasure (P.noise s) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance panel_prob (s b : ι → ℝ) (t : ℝ) : IsProbabilityMeasure (P.panel s b t) := by
  unfold panel
  infer_instance

omit [IsProbabilityMeasure P.law] in
theorem panel_from_shifts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ι → ℝ} {X : ι → Ω → ℝ}
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hm : ∀ i, μ.map (X i) = P.noise (s i)) (b : ι → ℝ) (t : ℝ) :
    μ.map (fun ω i => b i*t + X i ω) = P.panel s b t := by
  have h := hi.comp (fun i (z : ℝ) => b i*t+z) (fun _ => by fun_prop)
  have h₁ := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_const.add (hx i)).aemeasurable)).mp h
  have h₂ (i) : μ.map ((fun z => b i*t+z) ∘ X i) = P.marginal (s i) (b i*t) := by
    rw [← Measure.map_map (by fun_prop) (hx i),hm i]
    rfl
  exact h₁.trans (congrArg Measure.pi (funext h₂))

omit [Fintype ι] in
private theorem deficit_finite {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (I : Finset ι) :
    1 - ∏ i ∈ I, a i ≤ ∑ i ∈ I, (1 - a i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hl := Finset.prod_le_one (s := s) (f := a) (fun i _ => (ha i).1) (fun i _ => (ha i).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha i).2) (sub_nonneg.mpr hl)]

theorem panel_bound {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (b : ι → ℝ)
    (t u : ℝ) {A : Set (ι → ℝ)} (ha : MeasurableSet A) :
    (P.panel s b t).real A ≤ 2*(P.panel s b u).real A +
      4*(P.upperConstant * P.energy s b (t-u)) := by
  let f := fun v i x => P.pdf (s i) (x-b i*v)
  have hd (v i) : Density volume (P.marginal (s i) (b i*v)) (f v i) := P.density _ _
  let r := fun i => ratio (f u i) (f t i)
  have hr (i) : Tilt (P.marginal (s i) (b i*u)) (P.marginal (s i) (b i*t)) (r i) :=
    (hd u i).tilt (hd t i)
  let R := fun x : ι → ℝ => ∏ i, r i (x i)
  have h : Tilt (P.panel s b u) (P.panel s b t) R := tensor hr
  have hm := Affinity.compare (s := fun _ => 1) h.integrable
    (by simp) (by simpa using h.mean) h.one (by simp) A
  rw [h.law A ha]
  simp only [one_pow,mul_one,setIntegral_const,smul_eq_mul] at hm
  apply hm.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold R panel energy
  rw [integral_fintype_prod_eq_prod r,Finset.mul_sum]
  refine (deficit_finite (fun i => (hr i).bounds) Finset.univ).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [show r i = ratio (f u i) (f t i) by rfl,(hd u i).affinity (hd t i)]
  have hl := P.pair_upper (s i) (b i*u) (b i*t) (hs i)
  rw [← mul_sub,← neg_sub t u,mul_neg] at hl
  simpa only [f,cost,neg_sq,abs_neg] using hl

assert_kernel_only panel_from_shifts
assert_kernel_only panel_bound
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
