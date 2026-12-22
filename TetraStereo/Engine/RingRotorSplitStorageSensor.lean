import TetraStereo.Engine.RingRotorSplitStorageSeparate

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι Ω : Type*} [MeasurableSpace Ω] {S : Schedule ι}

structure Sensor (ι Ω : Type*) [MeasurableSpace Ω] where
  report : Record ι × Ω → Record ι
  meas : Measurable report

namespace Sensor
variable (R : Sensor ι Ω) (τ : Measure Ω)

def bath (ι : Type*) := (white (ι × ℕ)).prod τ

def output (S : Schedule ι) (u : Phase ι) (x : Kicks ι × Ω) :=
  R.report (S.positions u x.1,x.2)

def law (S : Schedule ι) (u : Phase ι) := (bath τ ι).map (R.output S u)

lemma output_meas (hm : S.Regular) (u : Phase ι) : Measurable (R.output S u) :=
  R.meas.comp ((S.measurable_positions u hm).prodMap measurable_id)

variable [Fintype ι]

def bounded (B : Budget S) (u : Phase ι) := ∀ᵐ x ∂bath τ ι,
  B.Fits (S.positions u x.1) (R.output S u x)

omit [Fintype ι] in
def interior (A : Cells S) (u : Phase ι) := ∀ᵐ x ∂bath τ ι,
  A.admissible (S.positions u x.1) (R.output S u x)

theorem outside [StandardBorelSpace Ω] [SFinite τ] (B : Budget S) (A : Cells S)
    (u v : Phase ι) (hu : R.bounded τ B u) (hv : R.bounded τ B v)
    (hu' : R.interior τ A u) (hv' : R.interior τ A v)
    (h : mid S 0 v - mid S 0 u ∉ A.differences) :
    R.law τ S u ⟂ₘ R.law τ S v := by
  obtain ⟨D,_,hd⟩ := B.decode
  have hg : ∀ᵐ x ∂bath τ ι, ∀ u : Phase ι, ∀ r, B.Fits (S.positions u x.1) r →
      D r = mid S 0 u + ∑' j, correction S (S.positions u x.1) r j :=
    Measure.quasiMeasurePreserving_fst.ae hd
  refine separate (R.output_meas B.regular u) (R.output_meas B.regular v)
    (hg.and (hu.and hu')) (hg.and (hv.and hv')) ?_
  rintro x y ⟨hx,h₁,h₂⟩ ⟨hy,h₃,h₄⟩ he
  rw [he] at h₁ h₂
  exact h (A.agree B h₁ h₃ h₂ h₄ ((hx u _ h₁).symm.trans (hy v _ h₃)))

assert_kernel_only outside
end Sensor
end TetraStereo.Engine.RingSaddle.Split.Storage
