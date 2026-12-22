import TetraStereo.Engine.RingRotorSplitWidthLate

/-! # Joint weak limit for physical information and the maximal scalar cell radius -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → C(Interval,ℝ)} {Y : Ω' → C(Interval,ℝ)}
    {α K s c C v : ℝ} {L : ℝ≥0}

local instance : MeasurableSpace C(Interval,ℝ) := borel _
local instance : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

lemma information_meas {x : Ω → ℕ → ℝ} (hm : ∀ j, Measurable (fun ω => x ω j))
    (α : ℝ) (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun ω => information α n (x ω) i) := by
  unfold information walkSum
  exact (((hm i).exp.add measurable_const).pow_const _).mul
    (measurable_const.mul (Finset.measurable_fun_sum _ (fun j _ => hm j))).exp

variable [Fintype ι] [Unique ι] {S : Ω → Schedule ι}

/-- The clock has one functional limit and the laws on the right are
formed from the same path. The first physical term is indexed from zero,
the second is the diameter inside one admissible reporting cell at time i+1. -/
theorem physical_joint (D : Device ι) (H : ∀ ω, CompactSteps (S ω))
    (ha : 0 ≤ α) (hv : 0 < v) (hc : 0 < c) (hL : 0 < (L:ℝ))
    (hs : 0 ≤ s) (hδ : Power.Size (fun n => D.mesh (n-1)) s)
    {x : Ω → ℕ → ℝ} (hx : ∀ j, Measurable (fun ω => x ω j))
    (hG : ∀ j, Measurable (fun ω => D.oscillation (H ω) j))
    (hm : ∀ n, Measurable (X n)) (hy : AEMeasurable Y ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map Y, Measure.isProbabilityMeasure_map hy⟩))
    (h : ∀ᵐ ω ∂μ,
      c ≤ (H ω).lo ∧ (H ω).hi ≤ C ∧ (∀ j, AntilipschitzWith L (frame (S ω) j)) ∧
      (∀ j, (S ω).a j / (S ω).b j = exp (x ω j)) ∧ (∀ j, |x ω j| ≤ K) ∧
      ∀ n, Nodes (x ω) n v (X n ω)) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun n => ⟨μ.map (pair v (fun m ω => information α m (x ω))
        (fun m ω => storage D (H ω) m) n),
        Measure.isProbabilityMeasure_map (pair_meas (information_meas hx α)
          (fun _ i => hG i) v n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (extreme ∘ Y),
        Measure.isProbabilityMeasure_map (extreme_meas.comp_aemeasurable hy)⟩) := by

  obtain ⟨M,A,hA,hp⟩ := physical (K := K) (C := C) D ha hv hc hL hs hδ
  refine eventual_joint (M := M) hv (information_meas hx α)
    (fun _ i => hG i) hm hy hLaw hA hs ?_
  intro n hn
  filter_upwards [h] with ω hω
  obtain ⟨hl,hu,hi,hr,hk,hf⟩ := hω
  exact hp _ (H ω) hl hu hi _ hr hk _ hn _ (hf n)

assert_kernel_only physical_joint

end TetraStereo.Engine.RingSaddle.Width
