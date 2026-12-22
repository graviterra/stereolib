import TetraStereo.Engine.RingRotorSplitStorageShift

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι Ω : Type*} [MeasurableSpace Ω] {S : Schedule ι}

namespace Sensor
variable (R : Sensor ι Ω) (τ : Measure Ω)

/-- The same auxiliary signal may be shared among all the reports. -/
def Causal : Prop := ∀ q p : Record ι, ∀ z : Ω, ∀ m : ℕ,
  (∀ j < m, q j = p j) → ∀ j < m, R.report (q,z) j = R.report (p,z) j

def cost (S : Schedule ι) (m : ℕ) (x : Record ι × Ω) :=
  ∑ j ∈ range m, correction S x.1 (R.report x) j

def sample (S : Schedule ι) (u : Phase ι) (m : ℕ) (x : Kicks ι × Ω) :=
  R.cost S m (S.positions u x.1,x.2)

lemma cost_meas (hm : S.Regular) (m : ℕ) : Measurable (R.cost S m) := by
  have hg (n) : Measurable (term S n) := by
    have h₁ := hm.1 (n+1)
    have h₂ := hm.2 n
    unfold term frame
    fun_prop
  refine Finset.measurable_sum _ fun j _ =>
    ((hg j).comp ((measurable_pi_apply j).comp measurable_fst)).sub
      ((hg j).comp ((measurable_pi_apply j).comp R.meas))

lemma sample_meas (hm : S.Regular) (u : Phase ι) (m : ℕ) :
    Measurable (R.sample S u m) :=
  (R.cost_meas hm m).comp ((S.measurable_positions u hm).prodMap measurable_id)

variable [Fintype ι] [SFinite τ]

lemma sample_class (hm : S.Regular) (hc : R.Causal) (u : Phase ι) (m : ℕ) :
    Class ((bath τ ι).map (R.sample S u m))
      ((bath τ ι).map (R.cost S m ∘ Prod.map unpack id)) := by
  have hu : Measurable (unpack (ι := ι)) := by unfold unpack; fun_prop
  have hF := (R.cost_meas hm m).comp (hu.prodMap (measurable_id (α := Ω)))
  obtain ⟨h₁,h₂⟩ := pack_class S u hm m
  have hh : Class (((white (ι × ℕ)).map (pack S u m)).prod τ) (bath τ ι) :=
    ⟨h₁.prod .rfl,h₂.prod .rfl⟩
  have he := Measure.map_prod_map (white (ι × ℕ)) τ (pack_meas S u hm m) measurable_id
  rw [Measure.map_id] at he
  have hk : R.sample S u m =
      (R.cost S m ∘ Prod.map unpack id) ∘ Prod.map (pack S u m) id := by
    funext x
    have h (j) (hj : j < m) : S.positions u x.1 j = unpack (pack S u m x.1) j := by
      funext i
      simp [pack,unpack,hj]
    simp only [sample,cost,Function.comp_apply]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    simp only [correction,
      hc _ _ x.2 m h j hj',h j hj']
    rfl
  have hx := hh.push hF
  rw [he,Measure.map_map hF ((pack_meas S u hm m).prodMap measurable_id),← hk] at hx
  exact hx

assert_kernel_only sample_class
end Sensor
end TetraStereo.Engine.RingSaddle.Split.Storage
