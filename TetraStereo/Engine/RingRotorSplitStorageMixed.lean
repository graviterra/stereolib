import TetraStereo.Engine.RingRotorSplitStorageDevice

/-! # Almost-sure membership in the prescribed open cells for a mixed device -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

namespace Device
variable (D : Device ι)

omit [Fintype ι] in
lemma uniform_strict {w q z : ℝ} (hw : 0 < w) (hz : z ∈ Ioo (-(1/2):ℝ) (1/2)) :
    |q - (q + 2*w*z)| < w := by
  rw [abs_lt]
  constructor <;> nlinarith [hz.1,hz.2]

lemma cell_mem (q : Record ι) (z : Kicks ι) (n : ℕ)
    (hq : ∀ i k, q n i ≠ lattice (D.origin n i) (D.radius n) k - D.radius n)
    (hz : ∀ i, z (i,n) ∈ Ioo (-(1/2):ℝ) (1/2)) :
    q n ∈ D.cell n (D.sensor.report (q,z) n) := by
  have hr := D.nonneg n
  rcases hr.eq_or_lt with h|h
  · simp [cell,sensor,reading,h.symm]
  have hv : D.valid n (D.sensor.report (q,z) n) := by
    intro hg i
    simp only [sensor,reading,if_neg h.ne',if_pos hg]
    exact ⟨_,rfl⟩
  rw [cell,if_neg h.ne',if_pos hv,Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff h]
  intro i
  simp only [sensor,Pi.sub_apply,Real.norm_eq_abs,reading,if_neg h.ne']
  split
  · exact nearest_strict h (hq i)
  · exact uniform_strict h (hz i)

theorem supported (hm : S.Regular) (u : Phase ι) :
    ∀ᵐ x ∂Sensor.bath (draws ι) ι,
      ∀ n, S.positions u x.1 n ∈ D.cell n (D.sensor.output S u x n) := by
  have h₁ : ∀ᵐ x ∂Sensor.bath (draws ι) ι,
      ∀ n i k, S.positions u x.1 n i ≠ lattice (D.origin n i) (D.radius n) k - D.radius n :=
    Measure.quasiMeasurePreserving_fst.ae (no_grid_ties hm u D.origin D.radius)
  have h₂ : ∀ᵐ x ∂Sensor.bath (draws ι) ι, ∀ n i, x.2 (i,n) ∈ Ioo (-(1/2):ℝ) (1/2) :=
    Measure.quasiMeasurePreserving_snd.ae interior_draws
  filter_upwards [h₁,h₂] with x hx hx' n
  exact D.cell_mem _ _ n (hx n) (hx' n)

theorem bounded (B : Budget S) (he : D.radius = B.width) (u : Phase ι) :
    D.sensor.bounded (draws ι) B u := by
  filter_upwards [D.supported B.regular u] with x hx n
  exact (D.within (hx n)).trans_eq (congrFun he n)

assert_kernel_only cell_mem
assert_kernel_only supported
assert_kernel_only bounded
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
