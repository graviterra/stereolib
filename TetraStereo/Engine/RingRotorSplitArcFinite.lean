import TetraStereo.Engine.RingRotorSplitArcFormula

/-! # Velocity errors with the same Gaussian draws at every amplitude -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Real MeasureTheory ProbabilityTheory Set Filter Launch Launch.FiniteShift Arc

variable {ι : Type} [Fintype ι] (E : Experiment ι)

/-- One independent draw of each kind on each spectral line. -/
def vector (s : ℝ) (i : ι ⊕ ι) : ℝ :=
  Sum.elim (fun j => E.velocity j s) (fun j => E.displacement j s) i

def Z (s : ℝ) := score (E.vector s)

@[fun_prop] theorem measurable_Z (s : ℝ) : Measurable (E.Z s) := measurable_score _

theorem vector_energy (s : ℝ) : FiniteShift.energy (E.vector s) = 1 := by
  unfold FiniteShift.energy
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact E.unit_norm s

theorem Z_law (s : ℝ) : (standard (ι ⊕ ι)).map (E.Z s) = normal := by
  rw [Z, score_law, E.vector_energy]
  simp [normal]

theorem vector_inner (s t : ℝ) :
    (∑ i, E.vector s i * E.vector t i) = E.covariance s t := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

theorem quadratic (s t a b : ℝ) :
    FiniteShift.energy (fun i => a*E.vector s i + b*E.vector t i) =
    a^2+b^2+2*a*b*E.covariance s t := by
  calc
    _ = a^2*FiniteShift.energy (E.vector s) + b^2*FiniteShift.energy (E.vector t) +
        2*a*b*(∑ i, E.vector s i * E.vector t i) := by
      unfold FiniteShift.energy
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [E.vector_energy, E.vector_energy, E.vector_inner]; ring

theorem Z_pair (s t : ℝ) :
    PairLaw (standard (ι ⊕ ι)) (E.Z s) (E.Z t) (E.covariance s t) := by
  intro a b
  have he : (fun w => a*E.Z s w+b*E.Z t w) =
      score (fun i => a*E.vector s i + b*E.vector t i) := by
    funext w
    unfold Z FiniteShift.score
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, score_law, E.quadratic]

theorem covariance_abs (s t : ℝ) :
    -1 ≤ E.covariance s t ∧ E.covariance s t ≤ 1 := by
  have hn (a b : ℝ) : 0 ≤ a^2+b^2+2*a*b*E.covariance s t := by
    rw [← E.quadratic]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor <;> linarith [hn 1 1, hn 1 (-1)]

theorem velocity_opposite (s t : ℝ) :
    (standard (ι ⊕ ι)).real {w | E.Z s w * E.Z t w < 0} =
      arccos (E.covariance s t) / π :=
  (E.Z_pair s t).disagreement (E.measurable_Z s) (E.measurable_Z t)
    (E.covariance_abs s t).1 (E.covariance_abs s t).2

theorem Z_continuous (w : ι ⊕ ι → ℝ) : Continuous (fun s => E.Z s w) := by
  unfold Z FiniteShift.score
  refine continuous_finset_sum _ ?_
  intro i _
  apply Continuous.mul _ continuous_const
  apply continuous_iff_continuousAt.mpr
  intro s
  cases i with
  | inl i => exact (E.velocity_deriv i s).continuousAt
  | inr i => exact (E.displacement_deriv i s).continuousAt

/-- The true velocity is attained strictly between opposite signs. -/
theorem finite_crossing {s t d : ℝ} (hst : s < t) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : (E.response s = d ∧ E.response t = 1-d) ∨
         (E.response s = 1-d ∧ E.response t = d)) :
    1/2 - 2 * arcsin (√d) / π ≤
      (standard (ι ⊕ ι)).real {w | ∃ x ∈ Ioo s t, E.Z x w = 0} := by
  apply le_trans (E.passage_bound hd hd' h)
  rw [← E.velocity_opposite]
  refine measureReal_mono ?_
  intro w hw
  have hc : ContinuousOn (fun x => E.Z x w) (Icc s t) := (E.Z_continuous w).continuousOn
  change E.Z s w * E.Z t w < 0 at hw
  change ∃ x ∈ Ioo s t, E.Z x w = 0
  rcases mul_neg_iff.mp hw with ⟨h₁, h₂⟩|⟨h₁,h₂⟩
  · exact intermediate_value_Ioo' hst.le hc ⟨h₂,h₁⟩
  · exact intermediate_value_Ioo hst.le hc ⟨h₁,h₂⟩

assert_kernel_only Z_law
assert_kernel_only velocity_opposite
assert_kernel_only finite_crossing
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
