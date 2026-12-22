import TetraStereo.Engine.RingRotorSplitBiasNewGaussian

/-! # Finite-dimensional laws under a constant drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

abbrev Slice := (ℝ → ℝ) × ℝ

def sampleTimes (B : ℝ → Ω → ℝ) (S : Finset ℝ) (t : ℝ) (ω : Ω) : Slice :=
  (fun u => if u ∈ S then B u ω else 0, B t ω)

def extendSlice (s : ℝ) (x : Slice × ℝ) : Slice :=
  (fun u => if u = s then x.1.2 else x.1.1 u, x.1.2 + x.2)

theorem extendSlice_meas (s : ℝ) : Measurable (extendSlice s) := by
  refine Measurable.prodMk (measurable_pi_lambda _ ?_) (by fun_prop)
  intro u
  split_ifs <;> fun_prop

theorem sampleTimes_meas {S : Finset ℝ} (ht : 0 ≤ t) (hS : ∀ u ∈ S, u ∈ Icc 0 t)
    (h : ∀ u, 0 ≤ u → Measurable[ℱ u] (B u)) : Measurable[ℱ t] (sampleTimes B S t) := by
  letI := ℱ t
  refine Measurable.prodMk (measurable_pi_lambda _ ?_) (h _ ht)
  intro u
  by_cases hu : u ∈ S
  · simp only [if_pos hu]
    exact (h _ (hS u hu).1).mono (ℱ.mono (hS u hu).2) le_rfl
  · simp only [if_neg hu]
    exact measurable_const

theorem Process.drift_adapted (P : Process μ ℱ B) (k : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Measurable[ℱ t] (drift B k t) := measurable_const.add (P.adapted _ ht)

variable [IsProbabilityMeasure μ]

def weighted (B : ℝ → Ω → ℝ) (k t : ℝ) (μ : Measure Ω) :=
  μ.withDensity (fun ω => density k t (B t ω))

theorem density_prod_map {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {F : Ω → A} {G : Ω → D} (hF : Measurable F) (hG : Measurable G)
    {f : A → ℝ≥0∞} {g : D → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun F G μ) :
    (μ.withDensity (fun ω => f (F ω) * g (G ω))).map (fun ω => (F ω, G ω)) =
    ((μ.withDensity (fun ω => f (F ω))).map F).prod ((μ.map G).withDensity g) := by
  let h := fun x : A × D => f x.1 * g x.2
  have hh : Measurable h := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp hi
  exact (density_map μ (hF.prodMk hG) hh).trans (by
    rw [hp, density_map μ hF hf,prod_withDensity hf hg])

omit m in
theorem sampleTimes_insert (s t : ℝ) (S : Finset ℝ) (B : ℝ → Ω → ℝ) :
    sampleTimes B (insert s S) t = extendSlice s ∘
      (fun ω => (sampleTimes B S s ω,B t ω - B s ω)) := by
  funext ω
  refine Prod.ext ?_ ?_
  · funext u
    by_cases hu : u = s <;> simp [Function.comp,extendSlice,sampleTimes,hu]
  · change B t ω = B s ω + (B t ω - B s ω)
    ring

omit [IsProbabilityMeasure μ] in
theorem weighted_eq (k s t : ℝ) :
    weighted B k t μ = μ.withDensity
      (fun ω => density k s (B s ω) * density k (t-s) (B t ω - B s ω)) := by
  apply congrArg (Measure.withDensity μ)
  funext ω
  simp only [density,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem Process.weighted_map (P : Process μ ℱ B)
    {S : Finset ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hS : ∀ u ∈ S, u ∈ Icc 0 s) (k : ℝ) :
    (weighted B k t μ).map (sampleTimes B (insert s S) t) =
      (((weighted B k s μ).map (sampleTimes B S s)).prod
        ((gaussianReal 0 (t-s).toNNReal).withDensity (density k (t-s)))).map (extendSlice s) := by
  let F := sampleTimes B S s
  let Y := fun ω => B t ω - B s ω
  let J := fun ω => (F ω,Y ω)
  have hF : Measurable[ℱ s] F := sampleTimes_meas hs hS P.adapted
  have hFm : Measurable F := hF.mono (ℱ.le _) le_rfl
  have hY : Measurable Y := (P.meas (hs.trans hst)).sub (P.meas hs)
  have hJ : Measurable J := hFm.prodMk hY
  let g := fun x : Slice => density k s x.2
  have hg : Measurable g := (measurable_density ..).comp measurable_snd
  have h := density_prod_map hFm hY hg (measurable_density k (t-s)) (P.indep_past hs hst hF)
  have hμ : μ.map Y = gaussianReal 0 (t-s).toNNReal := P.increments _ _ hs hst
  rw [hμ] at h
  rw [sampleTimes_insert, ← Measure.map_map (extendSlice_meas _) hJ, weighted_eq k s t]
  exact congrArg (Measure.map (extendSlice s)) h

assert_kernel_only Process.weighted_map
end TetraStereo.Engine.RingSaddle.Wiener
