import TetraStereo.Engine.RingRotorSplitBiasNewFLog

/-! # Logarithmic minimax accuracy for arbitrary comparable critical schedules -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable [IsProbabilityMeasure P.law]

theorem critical_minimax (hj : P.κ = 1 → P.left ≠ P.right) {m B : ℝ} (hm : 1 ≤ m)
    {b : ℕ → ℝ} (hb : ∀ i, |b i| ≤ B) (hc : Size (fun n => |b n|) (1/P.κ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (c*(Real.log N)^(-(1/P.κ))) ≤ P.precisionRisk 0 b m N ∧
      P.precisionRisk 0 b m N ≤ ENNReal.ofReal (C*(Real.log N)^(-(1/P.κ))) := by
  obtain ⟨u,v,hu,hv,hl⟩ := P.power_log hc
  obtain ⟨c,C,hc',hC,h⟩ := P.finite_minimax hj hm B
  let k := -(1/P.κ)
  have hk : k ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one P.small.le)
  refine ⟨c*v^k,C*u^k,by positivity,by positivity,?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl,hlog.eventually (eventually_ge_atTop (1/u))] with N hN hn
  have hl' : 0 < Real.log N := lt_of_lt_of_le (by positivity : 0 < 1/u) hn
  let S := ∑ i ∈ Finset.range N, |b i|^P.κ
  have hS : 1 ≤ S := le_trans (by rw [mul_comm]; exact (div_le_iff₀ hu).mp hn) hN.1
  have hs : 0 < S := one_pos.trans_le hS
  have ha := Real.rpow_le_rpow_of_nonpos (mul_pos hu hl') hN.1 hk
  have hb' := Real.rpow_le_rpow_of_nonpos hs hN.2 hk
  rw [Real.mul_rpow hu.le hl'.le] at ha
  rw [Real.mul_rpow hv.le hl'.le] at hb'
  have heq : (∑ i : Fin N, |firstN b N i|^P.κ) = S := Fin.sum_univ_eq_sum_range (fun i => |b i|^P.κ) N
  have he : 1 ≤ P.energy 0 (firstN b N) 1 := by
    simpa only [energy,Pi.zero_apply,mul_one,P.cost_pure,heq] using hS
  have h₀ (i : Fin N) : (0:ℝ) ≤ (0 : Fin N → ℝ) i := le_rfl
  obtain ⟨hp,hx⟩ := P.rate_spec h₀ he
  have hf := h (s := 0) (b := firstN b N) (fun i => ⟨le_rfl,zero_le_one⟩)
    (fun i => hb i) _ hp (P.root_le h₀ hp one_pos hx he) hx
  rw [P.rate_pure he] at hf
  rw [heq] at hf
  constructor
  · apply le_trans _ hf.1
    rw [mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb' hc'.le)
  · apply hf.2.trans
    rw [mul_assoc C]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hC.le)

assert_kernel_only critical_minimax
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
