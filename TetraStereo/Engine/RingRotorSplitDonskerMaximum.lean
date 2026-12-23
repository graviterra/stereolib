import TetraStereo.Engine.RingRotorSplitDonskerPhysical

/-! # Exact launch information converges to a Brownian maximum without a storage model -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dMaxM : MeasurableSpace C(Interval,ℝ) := borel _
local instance dMaxB : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

def precision (X : ℕ → Ω → ℝ) (α v : ℝ) (n : ℕ) (ω : Ω) :=
  scaled n (information α n (fun j => X j ω)) (2*level v n)

theorem precision_meas (hx : ∀ j, Measurable (X j)) (α v : ℝ) (n : ℕ) :
    Measurable (precision X α v n) :=
  (Finset.measurable_fun_sum _ (fun i _ =>
    information_meas (x := fun ω j => X j ω) hx α n i)).log.div_const _

theorem WalkLaw.precision_iid (H : WalkLaw μ X K) (P : Wiener.Process ν ℱ B)
    {α : ℝ} (ha : 0 ≤ α) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => ⟨μ.map (precision X α (variance (X 0) μ) n), Measure.isProbabilityMeasure_map
        (precision_meas H.meas _ _ n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (peak ∘ unitPath P), Measure.isProbabilityMeasure_map
        (peak_cont.measurable.comp (unitPath_meas P)).aemeasurable⟩) := by
  let v := variance (X 0) μ
  refine Response.mapping_laws_on (G := fun _ => {ω | ∀ j, |X j ω| ≤ K})
    (fun n => (fine_meas H.meas v (n+1)).aemeasurable)
    (unitPath_meas P).aemeasurable ((H.donsker P).comp (tendsto_add_atTop_nat 1))
    (fun n => (precision_meas H.meas α v n).aemeasurable)
    (peak_cont.measurable.comp (unitPath_meas P)).aemeasurable
    (fun _ => ae_all_iff.mpr H.clock.bounded) ?_
  filter_upwards with ω
  intro u hu w hw ht
  refine comparison (F := fun i => information α (u i) (fun j => X j (w i))) hu
    (by norm_num : (0:ℝ) < 2) H.positive ((peak_cont.tendsto _).comp ht)
    (a := allowance K α) (b := 0) ?_
  intro i
  exact information_panel (fine_nodes X v (u i) (w i)) H.positive (hw i) ha (by simp [budget])

assert_kernel_only WalkLaw.precision_iid
end TetraStereo.Engine.RingSaddle.Width
