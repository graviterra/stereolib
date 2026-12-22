import TetraStereo.Engine.RingRotorSplitStorageBudget

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

namespace Budget
variable (B : Budget S)

lemma decode_one (i : ι) :
    ∃ D : Record ι → ℝ, Measurable D ∧ ∀ᵐ w ∂white (ι × ℕ), ∀ u : Phase ι,
      ∀ r, B.Fits (S.positions u w) r → D r = mid S 0 u i +
        (∑' j, correction S (S.positions u w) r j) i := by
  let j := fun n : ℕ => (i,n+1)
  have hj : Function.Injective j := fun _ _ h => Nat.succ.inj (congrArg Prod.snd h)
  obtain ⟨T,hT,ht⟩ := robust j (load S i) hj (B.charge i)
  refine ⟨T ∘ (fun r n => load S i n * readoutCell S i r n),
    hT.comp (cell_meas S i B.regular),?_⟩
  filter_upwards [ht] with w hw
  intro u r hr
  let q := S.positions u w
  let f := fun n => mid S 0 u i + (∑ k ∈ range (n+1),correction S q r k i) +
    localError S i q r n
  apply hw f
  · have hg := (tendsto_pi_nhds.mp (B.series hr).hasSum.tendsto_sum_nat i).comp
      (tendsto_add_atTop_nat 1)
    have hh := (hg.const_add (mid S 0 u i)).add (B.vanishes hr i)
    rw [add_zero] at hh
    simpa only [Function.comp_def,Finset.sum_apply,f,q] using hh
  · exact measured_report S i B.drift (B.decay i) u w r

/-- Simultaneous over the launch and every report satisfying the bounds,
including arbitrary noncausal reports. There is one null exception in the bath. -/
theorem decode :
    ∃ D : Record ι → ι → ℝ, Measurable D ∧ ∀ᵐ w ∂white (ι × ℕ), ∀ u : Phase ι,
      ∀ r, B.Fits (S.positions u w) r → D r = mid S 0 u +
        ∑' j, correction S (S.positions u w) r j := by
  choose f hf ha using B.decode_one
  refine ⟨fun q i => f i q,measurable_pi_lambda _ hf,?_⟩
  filter_upwards [ae_all_iff.mpr ha] with w hw
  exact fun u r hr => funext fun i => hw i u r hr

assert_kernel_only decode
end Budget
end TetraStereo.Engine.RingSaddle.Split.Storage
