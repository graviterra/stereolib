import TetraStereo.Engine.RingRotorSplitStorageMargins

/-! # The polynomial mesh corollary, including recovery, overlap and separation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open scoped NNReal
open Filter
variable {ι : Type*} {S : Schedule ι} (D : Device ι) {p s : ℝ}

lemma polynomial_bound (hδ : Power.Size (fun n => D.mesh (n-1)) s) (hs : 0 ≤ s) :
    ∃ W : ℝ, ∀ n, D.radius n ≤ W := by
  obtain ⟨_,C,_,hC,ht⟩ := hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  let A := ∑ n ∈ Finset.range N, D.radius n
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => D.nonneg _
  refine ⟨A+C,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (Finset.single_le_sum (f := D.radius) (fun i _ => D.nonneg i)
      (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_right hC.le)
  have hb := (hN (n+1) (by omega)).2
  have hp : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  have he := Real.rpow_le_rpow_of_exponent_le hp (neg_nonpos.mpr hs)
  rw [Real.rpow_zero] at he
  have h := hb.trans (mul_le_of_le_one_right hC.le he)
  simp only [Nat.add_sub_cancel,mesh] at h
  linarith

variable [Fintype ι] [Nonempty ι]

/-- At the critical energy power the full position record recovers the launch
level. At the critical width power the mixed report laws already agree on
all null events. The mesh in the power hypothesis starts at physical frame one. -/
theorem polynomial (H : CompactSteps S) {L : NNReal}
    (hl : ∀ n, AntilipschitzWith L (frame S n))
    (ho : ∀ n, Function.Surjective (frame S n))
    (ha : poly S p) (hδ : Power.Size (fun n => D.mesh (n-1)) s) (hs : 0 ≤ s) :
    (1/2 < p → ∀ u v, Class (S.law u) (S.law v) ∧ Class (D.law S u) (D.law S v)) ∧
    (p ≤ 1/2 →
      (∃ T : Record ι → ι → ℝ, Measurable T ∧
        ∀ᵐ w ∂white (ι × ℕ), ∀ u, T (S.positions u w) = mid S 0 u) ∧
      ((∀ u v, Class (D.law S u) (D.law S v)) ↔ s ≤ 1+p) ∧
      (1+p < s → (∃ r : ℝ, 0 < r ∧ D.neighboring S r) ∧
        D.separated S (H.hi * ∑' j, D.weight S j))) := by
  constructor
  · intro hp u v
    have h := (energy_phase H ha).mpr hp
    exact ⟨exact_finite H h u v,D.finite_energy H h u v⟩
  intro hp
  have he := mt (energy_phase H ha).mp (not_lt.mpr hp)
  have hw := D.width_phase H ha hδ
  obtain ⟨W,hW⟩ := D.polynomial_bound hδ hs
  have hi : Invertible S := fun j => ⟨⟨L,hl j⟩,ho j⟩
  refine ⟨exact_infinite H he,?_,?_⟩
  · rw [D.all_iff H he hl ho hW,hw,not_lt]
  · exact fun h => D.near_far H hi he (hw.mpr h) (D.exists_positive hδ)

assert_kernel_only polynomial_bound
assert_kernel_only polynomial

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
