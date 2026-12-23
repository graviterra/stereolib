import TetraStereo.Engine.RingRotorSplitMatrixRotExact

/-! # The Gaussian and cusp thresholds for the actual rotating observation law -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J

open MeasureTheory ProbabilityTheory Power GaussianBound


variable {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
    (hF : ∀ n v z, ‖S.cell n v - S.cell n z‖ ≤ C*‖v-z‖)
    {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include hh hC hB hF hc ht



theorem white_gate : Gate (white (Fin 2 × ℕ)) H L p 1 := by
  refine ⟨J.gaussian hh hC hB hF hc ht,fun n x y hxy =>
    J.resume (by norm_num : (0:ℝ) < 2) le_rfl (fun _ => le_rfl) gaussian_admits n x y
      (hxy.imp_right fun hp => ?_)⟩
  simpa [cost] using (J.signal_phase hc ht).mpr hp

variable (P : Robust.Cusp) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hS : ∀ n, s n ≤ 1)
    (hj : P.κ = 1 → P.left ≠ P.right)
    {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    (hm : ∀ j : Fin 2 × ℕ, μ.map (fun w => w j) = P.noise (s j.2))
include hs hS hj hi hm

theorem cusp_gate {b : ℝ} (hb : (∃ q, Size s q ∧ b = min (2/P.κ) (1+(2-P.κ)*q)) ∨
      ((∀ n, s n = 0) ∧ b = 2/P.κ)) : Gate μ H L p b := by
  constructor
  · intro hp
    refine J.cusp hh hC hB hF hc ht P hs hS hj ?_ hi hm
    rcases hb with ⟨q,hq,rfl⟩|⟨hz,rfl⟩
    · exact .inl ⟨q,hq,hp⟩
    · exact .inr ⟨hz,hp⟩
  · intro n x y hxy
    refine J.resume P.small P.large.le hs (cusp_admits P hs hi hm) n x y
      (hxy.imp_right fun hp => ?_)
    have h' : ¬ Diverges (fun k => cost P.κ (s k) (signal S a (k-1))) := by
      have ht' := J.signal_size hc ht
      rcases hb with ⟨q,hq,rfl⟩|⟨hz,rfl⟩
      · exact fun hd => (not_le.mpr hp) ((joint_phase P.small P.large.le ht' hq hs).mp hd)
      · simp only [hz]
        exact fun hd => (not_le.mpr hp) ((joint_unsmoothed_phase P.small P.large.le ht').mp hd)
    have hh' : Summable (fun k => cost P.κ (s k) (signal S a (k-1))) :=
      by_contra fun hn => h' ((not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun k => cost_nonneg (hs k) P.κ (signal S a (k-1)))).mp hn)
    rw [← summable_nat_add_iff 1] at hh'
    simpa using hh'

assert_kernel_only white_gate
assert_kernel_only cusp_gate
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
