import TetraStereo.Engine.RingRotorSplitMatrixRotPass

/-! # Arbitrarily large finite collections of safe projected shifts -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)

open Split.Storage.Device (Admissible adjust_rows draws)
open Split.Storage (bilip unpack)
variable {C : ℝ} (F : Regular S C)


open Classical in
def Rich (D : Panel) (S : Model (Fin 2)) (μ : Measure (Bath (Fin 2))) (p : ℝ)
    (x : Phase (Fin 2)) := ∀ᵐ w ∂bath μ, ¬ Summable (fun n =>
      if D.safe (fun j => (S.positions x w.1 j).ofLp) w.2 n then D.width p n else 0)

variable {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J hc ht

theorem collect (x : Phase (Fin 2)) (hx : D.Rich S μ p x) (B : ℝ) :
    ∀ᵐ w ∂bath μ, ∃ I : Finset ℕ, B < ∑ j ∈ I, D.stock S a j ∧
      ∀ j ∈ I, 0 < D.radius j ∧ D.clear (S.positions x w.1) w.2 j := by
  classical
  filter_upwards [hx] with w hw
  let T := D.clear (S.positions x w.1) w.2
  let f := fun j => if T j then D.radius j else 0
  have h : ¬ Summable (fun j => f j / ‖S.P (j+1) a‖) := by
    rw [J.mesh_iff hc ht f]
    simpa only [f,ite_mul,zero_mul,T,clear,width] using hw
  have hp (j) : 0 ≤ f j / ‖S.P (j+1) a‖ :=
    div_nonneg (ite_nonneg (D.nonneg j) le_rfl) (norm_nonneg _)
  obtain ⟨I,hI⟩ : ∃ I : Finset ℕ, B < ∑ j ∈ I, f j / ‖S.P (j+1) a‖ := by
    by_contra! he
    exact h (summable_of_sum_le hp he)
  refine ⟨I.filter (fun j => 0 < D.radius j ∧ T j),?_,fun j hj => (mem_filter.mp hj).2⟩
  rw [sum_filter]
  refine hI.trans_eq (sum_congr rfl fun j _ => ?_)
  rcases (D.nonneg j).eq_or_lt with hj|hj
  · simp [f,← hj]
  simp [f,hj,stock,ite_div]

assert_kernel_only collect
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
