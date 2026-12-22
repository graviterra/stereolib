import TetraStereo.Engine.RingRotorSplitStorageThreshold

/-! # Open-cell oscillation and exclusion of a nonzero boundary -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open Filter
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S) {n : ℕ} {x : ι → ℝ}

/-- Supremum of the distances between two frame values divided by the
absolute signed product, for positions inside the same reporting cell. -/
def oscillation (H : CompactSteps S) (n : ℕ) :=
  sSup ((fun d => ‖d‖) '' (D.cells H.opened).row n)

lemma osc_le (n : ℕ) : D.oscillation H n ≤ H.hi * D.weight S n := by
  refine csSup_le ⟨_,0,D.row_zero H n,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact D.row_bound H hd

lemma osc_ge (h : x ∈ (D.cells H.opened).row n) : ‖x‖ ≤ D.oscillation H n := by
  refine le_csSup ⟨H.hi * D.weight S n,?_⟩ ⟨x,h,rfl⟩
  rintro _ ⟨d,hd,rfl⟩
  exact D.row_bound H hd

lemma osc_nn (n : ℕ) : 0 ≤ D.oscillation H n :=
  (norm_nonneg _).trans (D.osc_ge H (D.row_zero H n))

theorem osc_strict (h : x ∈ (D.cells H.opened).row n) (hx : x ≠ 0) :
    ‖x‖ < D.oscillation H n := by
  have hr := (D.cells H.opened).room (fun j => (H.step j).ne') h hx
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    simpa using ((continuous_id.smul (continuous_const (y := x))).continuousWithinAt
      (x := (1:ℝ)) (s := Ioi 1)).tendsto
  obtain ⟨t,h₁,h₂⟩ := ((ht.eventually hr).and self_mem_nhdsWithin).exists
  have ht' : 1 < t := h₂
  refine lt_of_lt_of_le ?_ (D.osc_ge H h₁)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ht')]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hx) ht'

theorem osc_sum (hs : Summable (D.weight S)) : Summable (D.oscillation H) :=
  Summable.of_nonneg_of_le (D.osc_nn H) (D.osc_le H) (hs.mul_left H.hi)

assert_kernel_only osc_strict
assert_kernel_only osc_sum

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
