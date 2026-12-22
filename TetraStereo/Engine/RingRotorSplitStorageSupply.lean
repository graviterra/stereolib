import TetraStereo.Engine.RingRotorSplitStorageSlide

/-! # Distributing a launch gap across a finite collection of usable positions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open scoped NNReal
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
variable {L : NNReal} {J : Finset ℕ}

theorem supply (H : CompactSteps S) (δ : ι → ℝ)
    (hJ : 4 * (L:ℝ) * ‖δ‖ < ∑ j ∈ J, D.weight S j) (hr : ∀ j ∈ J, 0 < D.radius j) :
    ∃ d : Record ι, δ = ∑ j ∈ J, d j ∧
      ∀ j ∈ J, (L:ℝ) * (|scale S (j+1)| * ‖d j‖) < D.radius j / 2 := by
  let T := ∑ j ∈ J, D.weight S j
  have ht : 0 < T := lt_of_le_of_lt (by positivity) hJ
  refine ⟨fun j => (D.weight S j / T) • δ,?_,?_⟩
  · rw [← Finset.sum_smul,← Finset.sum_div]
    change δ = (T/T) • δ
    rw [div_self ht.ne',one_smul]
  intro j hj
  have hp := abs_pos.mpr (scale_ne S (fun n => (H.step n).ne') (j+1))
  have hu := hr j hj
  have hh : 0 < D.weight S j / T := by unfold weight mesh; positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have h' : 4 * (L:ℝ) * ‖δ‖ < T := hJ
  calc
    _ = (D.radius j / 2) * ((4 * (L:ℝ) * ‖δ‖) / T) := by
      unfold weight mesh
      field_simp
      ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) ((div_lt_one ht).mpr h')

theorem adjust_trace (H : CompactSteps S) (hl : ∀ n, AntilipschitzWith L (frame S n))
    (ho : ∀ n, Function.Surjective (frame S n)) (u v : Phase ι) {m : ℕ}
    (hm : J ⊆ Finset.range m)
    (hJ : 4 * (L:ℝ) * ‖mid S 0 v - mid S 0 u‖ < ∑ j ∈ J, D.weight S j)
    (hr : ∀ j ∈ J, 0 < D.radius j)
    {P : Kicks ι → Prop} (hp : ∀ᵐ x ∂white (ι × ℕ), P x) :
    ∀ᵐ x ∂white (ι × ℕ), ∃ y, P y ∧
      (∀ j ∈ J, ‖trace S u (m+1) x j - trace S v (m+1) y j‖ < D.radius j / 2) ∧
      ∀ j ∉ J, trace S u (m+1) x j = trace S v (m+1) y j := by
  obtain ⟨d,hd,ht⟩ := D.supply H _ hJ hr
  choose f hf hg using fun j => slide H j (hl j) (ho j) (d j)
  filter_upwards [adjust_rows J f (fun j _ => hf j) hp] with x hx
  obtain ⟨y,hy,hf',he⟩ := hx
  refine ⟨y,hy,?_,?_⟩
  · intro j hj
    have h₁ := Nat.lt_succ_of_lt (Finset.mem_range.mp (hm hj))
    rw [trace_head S u _ _ h₁,trace_head S v _ _ h₁,hf' j hj]
    exact (hg j _).2.trans_lt (ht j hj)
  · intro j hj
    by_cases h₁ : j < m
    · have h₂ := Nat.lt_succ_of_lt h₁
      rw [trace_head S u _ _ h₂,trace_head S v _ _ h₂,he _ hj]
    apply level_match (S := S) (fun n => (H.step n).ne') u v m x y _ _ j (le_of_not_gt h₁)
    · rw [hd,← Finset.sum_subset hm (fun i _ hi => by rw [he i hi,sub_self])]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hf' i hi,(hg i _).1]
    · intro i hi
      exact he i (fun him => not_lt_of_ge hi (Finset.mem_range.mp (hm him)))

assert_kernel_only supply
assert_kernel_only adjust_trace

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
