import TetraStereo.Engine.RingRotorSplitStorageScalar

/-! # The full scalar overlap interval and its sharp singular boundary -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open Filter
variable {ι : Type*} [Fintype ι] [Unique ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S) {n : ℕ} {x : ι → ℝ}

theorem scalar_union :
    x ∈ (D.cells H.opened).differences ↔
      x = 0 ∨ ∃ m : ℕ, ‖x‖ < ∑ j ∈ Finset.range m, D.oscillation H j := by
  constructor
  · rintro ⟨m,d,hd,rfl⟩
    by_cases he : ∀ j ∈ Finset.range m, d j = 0
    · exact Or.inl (Finset.sum_eq_zero he)
    push Not at he
    obtain ⟨k,hk,hne⟩ := he
    exact .inr ⟨m,(norm_sum_le _ _).trans_lt (Finset.sum_lt_sum
      (fun j hj => D.osc_ge H (hd j (Finset.mem_range.mp hj)))
      ⟨k,hk,D.osc_strict H (hd k (Finset.mem_range.mp hk)) hne⟩)⟩
  rintro (rfl|⟨m,hm⟩)
  · exact ⟨0,0,by simp⟩
  let R := ∑ j ∈ Finset.range m, D.oscillation H j
  have hr : 0 < R := lt_of_le_of_lt (norm_nonneg _) hm
  refine ⟨m,fun j => (D.oscillation H j / R) • x,?_,?_⟩
  · intro j _
    rcases (D.osc_nn H j).eq_or_lt with he|he
    · simpa [← he] using D.row_zero H j
    apply D.scalar_row H
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < D.oscillation H j / R),
      div_mul_eq_mul_div,div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left hm he
  · rw [← Finset.sum_smul,← Finset.sum_div]
    change x = (R/R) • x
    rw [div_self hr.ne',one_smul]

theorem scalar_interval (hs : Summable (D.weight S)) :
    x ∈ (D.cells H.opened).differences ↔
      x = 0 ∨ ‖x‖ < ∑' j, D.oscillation H j := by
  rw [D.scalar_union H]
  have ht := D.osc_sum H hs
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨m,hm⟩
    exact hm.trans_le (ht.sum_le_tsum _ (fun j _ => D.osc_nn H j))
  · intro hm
    exact (ht.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hm)).exists

theorem scalar_singularity (hi : Invertible S)
    (h : ¬ Summable (fun n => scale S (n+1)^2)) (hs : Summable (D.weight S))
    (u v : Phase ι) :
    D.law S u ⟂ₘ D.law S v ↔ mid S 0 v ≠ mid S 0 u ∧
      (∑' j, D.oscillation H j) ≤ ‖mid S 0 v - mid S 0 u‖ := by
  rw [D.singular_iff H hi h hs]
  exact (not_congr (D.scalar_interval H hs)).trans (by rw [not_or,not_lt,sub_eq_zero])

assert_kernel_only scalar_union
assert_kernel_only scalar_interval
assert_kernel_only scalar_singularity

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
