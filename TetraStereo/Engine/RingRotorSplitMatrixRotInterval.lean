import TetraStereo.Engine.RingRotorSplitMatrixRotOverlap

/-! # Every strictly smaller projected displacement occurs in finitely many open cells -/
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


variable {C : ℝ} (F : Regular S C)
include F

theorem one_row {t : ℝ} {n : ℕ} (ht : |t| < D.osc H L n) :
    t ∈ D.differences H L n := by
  obtain ⟨_,⟨r,x,y,hx,hy,rfl⟩,he⟩ := exists_lt_of_lt_csSup ⟨_,D.zero_mem n⟩ ht
  have hc : Convex ℝ (D.cell n r.ofLp) := by
    unfold Split.Storage.Device.cell
    split
    · exact convex_singleton _
    split
    · exact convex_ball _ _
    · exact convex_empty
  let f := fun z : Lab => line H L n (WithLp.toLp 2 z) - line H L n y
  have hf : Continuous f := by
    have hv : Continuous (WithLp.toLp 2 : Lab → Plane) := PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)
    exact ((H.inverseRow L (n+1)).continuous.comp
      (hv.comp (raw_lip F n).continuous)).sub continuous_const
  have hh : |t| ∈ Set.Icc (f y.ofLp) (f x.ofLp) := ⟨by simp [f],he.le⟩
  obtain ⟨z,hz,he'⟩ := hc.isPreconnected.intermediate_value hy hx hf.continuousOn hh
  change line H L n (WithLp.toLp 2 z) - line H L n y = |t| at he'
  rcases abs_choice t with ha|ha
  · exact ⟨r,WithLp.toLp 2 z,y,hz,hy,(he'.trans ha).symm⟩
  exact ⟨r,y,WithLp.toLp 2 z,hy,hz,by rw [← neg_sub,he',ha,neg_neg]⟩

theorem finite_reach {t : ℝ} {m : ℕ} (ht : |t| < ∑ j ∈ range m, D.osc H L j) :
    D.Reach H L m t := by
  let R := ∑ j ∈ range m, D.osc H L j
  have hp : 0 < R := lt_of_le_of_lt (abs_nonneg _) ht
  refine ⟨fun j => D.osc H L j / R * t,fun j _ => ?_,?_⟩
  · rcases (D.osc_nonneg (H:=H) (L:=L) F j).eq_or_lt with h|h
    · simpa [← h] using D.zero_mem (H:=H) (L:=L) j
    apply D.one_row F
    rw [abs_mul,abs_of_pos (div_pos h hp),div_mul_eq_mul_div,div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left ht h
  · rw [← sum_mul,← sum_div]
    change t = R / R * t
    rw [div_self hp.ne',one_mul]

theorem reach {t : ℝ} (hs : Summable (D.osc H L))
    (ht : |t| < D.radiusStar H L) : ∃ m, D.Reach H L m t := by
  obtain ⟨m,hm⟩ := (hs.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds ht)).exists
  exact ⟨m,D.finite_reach F hm⟩

assert_kernel_only one_row
assert_kernel_only reach
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
