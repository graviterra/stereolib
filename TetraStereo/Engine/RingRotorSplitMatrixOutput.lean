import TetraStereo.Engine.RingRotorSplitMatrixTracks

/-! # One report decoder for all trajectories and all finite weighted precisions -/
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


open MeasureTheory GaussianBound

omit J in
def Corrected (μ : Measure (Bath (Fin 2))) (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ)
    (p : ℝ) :=
  ∃ T : Record (Fin 2) → ℝ, Measurable T ∧
    ∀ᵐ w ∂μ, ∀ (x : Phase (Fin 2)) (r : Record (Fin 2)),
      Summable (fun j : ℕ => ‖r j - S.positions x w j‖ * ((j+1:ℕ):ℝ)^(p/2)) →
      let V := fun j => S.cell j (S.positions x w j) - S.cell j (r j)
      Summable (fun j => H.inverseRow L (j+1) (V j)) ∧
      T r = L (S.u x) + ∑' j, H.inverseRow L (j+1) (V j)

variable {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
    (hF : ∀ n v z, ‖S.cell n v - S.cell n z‖ ≤ C*‖v-z‖)
    {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include hh hC hB hF hc ht

theorem corrected {μ : Measure (Bath (Fin 2))}
    (hr : Robust.Readable μ (extracted S a) (signal S a)) :
    Corrected μ H L p := by
  obtain ⟨D,hm,hd⟩ := hr
  let f := fun (r : Record (Fin 2)) n => S.read S.reference r (index S a n)
  have hf : Measurable f := measurable_pi_lambda _ fun n =>
    (measurable_pi_apply (index S a n)).comp (S.measurable_read S.reference)
  refine ⟨D ∘ f,hm.comp hf,?_⟩
  filter_upwards [hd] with w hw x r hs
  have he := J.physical hh hC hB hF hc ht
    (m := fun j => ‖r j - S.positions x w j‖) (fun _ => norm_nonneg _)
  obtain ⟨hm',ht'⟩ := he.2.2 hs x w r (fun _ => le_rfl)
  exact ⟨hm',hw (f r) _ ht'⟩

theorem gaussian (hp : p ≤ 1) :
    Corrected (white (Fin 2 × ℕ)) H L p :=
  J.corrected hh hC hB hF hc ht (J.white_read hc ht hp)

assert_kernel_only corrected
assert_kernel_only gaussian
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
